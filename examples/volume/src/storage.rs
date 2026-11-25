use crate::{Error, Result, db};
use rusqlite::params;
use std::{
    cell::RefCell,
    collections::HashMap,
    fs::{File, OpenOptions},
    io::Write,
    os::unix::fs::FileExt,
    path::{Path, PathBuf},
};
use stockfoil::PayloadId;

/// Contiguous canonical payload slice directly inside an archived wire item
/// (or a transient `local.tmp` file during local commit assembly).
#[derive(Debug, Clone, Copy)]
pub struct Region {
    pub(crate) slot: u64,
    pub offset: u64,
    pub len: u64,
}

/// Stages a single local commit's canonical bytes in `local.tmp` until its
/// signed wire item is archived under `items/<key>` and the region is
/// re-pointed directly into that wire item.
pub(crate) struct LocalStaging {
    file: File,
    len: u64,
}

/// Direct item-file region catalog. Canonical payloads are read in O(1) via
/// `pread` directly from archived `Concatenated` wire items under `items/`,
/// with no separate `payloads` spool copy on disk.
pub struct Spool {
    dir: PathBuf,
    pub(crate) catalog: rusqlite::Connection,
    regions: HashMap<PayloadId, Region>,
    item_paths: Vec<PathBuf>,
    key_to_slot: HashMap<String, u64>,
    next_id: PayloadId,
    cached_fd: RefCell<Option<(u64, File)>>,
    _lock: File,
}

impl Spool {
    pub fn open(dir: &Path) -> Result<Self> {
        std::fs::create_dir_all(dir)?;
        std::fs::create_dir_all(dir.join("items"))?;
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join("volume.lock"))?;
        lock.try_lock()
            .map_err(|_| Error::Invalid("volume already open"))?;
        let catalog = db(&dir.join("catalog.sqlite"))?;
        catalog.execute_batch(
            "CREATE TABLE IF NOT EXISTS regions(
                id INTEGER PRIMARY KEY,
                item_key TEXT NOT NULL,
                offset INTEGER NOT NULL,
                len INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS items(
                key TEXT PRIMARY KEY,
                head BLOB NOT NULL,
                item_id BLOB NOT NULL
            );
            CREATE TABLE IF NOT EXISTS members(
                key TEXT NOT NULL REFERENCES items(key) ON DELETE CASCADE,
                nth INTEGER NOT NULL,
                id INTEGER NOT NULL REFERENCES regions(id),
                PRIMARY KEY(key, nth)
            );",
        )?;

        // Slot 0 is reserved for transient local commit staging (`local.tmp`).
        let mut item_paths = vec![dir.join("local.tmp")];
        let mut key_to_slot: HashMap<String, u64> = HashMap::new();
        let mut file_lens: HashMap<u64, u64> = HashMap::new();
        let mut regions = HashMap::new();
        let mut max_id: PayloadId = 0;

        {
            let mut stmt = catalog.prepare("SELECT id, item_key, offset, len FROM regions")?;
            let rows = stmt.query_map([], |r| {
                Ok((
                    r.get::<_, u64>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, u64>(2)?,
                    r.get::<_, u64>(3)?,
                ))
            })?;
            for row in rows {
                let (id, item_key, offset, len) = row?;
                let slot = match key_to_slot.get(&item_key).copied() {
                    Some(slot) => slot,
                    None => {
                        let path = dir.join("items").join(&item_key);
                        let file_len = std::fs::metadata(&path)
                            .map_err(|_| Error::Invalid("missing archived item"))?
                            .len();
                        let slot = item_paths.len() as u64;
                        item_paths.push(path);
                        key_to_slot.insert(item_key, slot);
                        file_lens.insert(slot, file_len);
                        slot
                    }
                };
                let file_len = file_lens[&slot];
                if offset.checked_add(len).is_none_or(|end| end > file_len) {
                    return Err(Error::Invalid("truncated archived item"));
                }
                regions.insert(id, Region { slot, offset, len });
                max_id = max_id.max(id);
            }
        }

        Ok(Self {
            dir: dir.to_path_buf(),
            catalog,
            regions,
            item_paths,
            key_to_slot,
            next_id: max_id.saturating_add(1),
            cached_fd: RefCell::new(None),
            _lock: lock,
        })
    }

    pub(crate) fn begin_local(&self) -> Result<LocalStaging> {
        // Clear any cached fd pointing at slot 0 before recreating `local.tmp`.
        let mut cached = self.cached_fd.borrow_mut();
        if cached.as_ref().is_some_and(|(slot, _)| *slot == 0) {
            *cached = None;
        }
        let file = OpenOptions::new()
            .create(true)
            .truncate(true)
            .read(true)
            .write(true)
            .open(self.dir.join("local.tmp"))?;
        Ok(LocalStaging { file, len: 0 })
    }

    pub(crate) fn append_local(&self, staging: &mut LocalStaging, bytes: &[u8]) -> Result<()> {
        staging.file.write_all(bytes)?;
        staging.len = staging
            .len
            .checked_add(bytes.len() as u64)
            .ok_or(Error::Invalid("payload too large"))?;
        Ok(())
    }

    pub(crate) fn finish_local(&mut self, mut staging: LocalStaging) -> Result<PayloadId> {
        staging.file.flush()?;
        let id = self.alloc_id()?;
        self.regions.insert(
            id,
            Region {
                slot: 0,
                offset: 0,
                len: staging.len,
            },
        );
        Ok(id)
    }

    /// Re-point a transient local `PayloadId` from `local.tmp` directly into its
    /// archived wire item `items/<key>` at `(offset, len)`.
    pub(crate) fn repoint_local(
        &mut self,
        id: PayloadId,
        item_key: &str,
        offset: u64,
        len: u64,
    ) -> Result<()> {
        let slot = self.slot_for_key(item_key);
        let mut cached = self.cached_fd.borrow_mut();
        if cached.as_ref().is_some_and(|(s, _)| *s == 0) {
            *cached = None;
        }
        self.regions.insert(id, Region { slot, offset, len });
        Ok(())
    }

    pub(crate) fn discard_local(&mut self, id: PayloadId) {
        if self.regions.get(&id).is_some_and(|r| r.slot == 0) {
            self.regions.remove(&id);
        }
        let mut cached = self.cached_fd.borrow_mut();
        if cached.as_ref().is_some_and(|(s, _)| *s == 0) {
            *cached = None;
        }
        let _ = std::fs::remove_file(self.dir.join("local.tmp"));
    }

    /// Allocate in-memory `PayloadId`s pointing directly at `(offset, len)`
    /// slices inside the already-archived wire item `items/<key>`.
    pub(crate) fn register_item_spans(
        &mut self,
        item_key: &str,
        spans: &[(u64, u64)],
    ) -> Result<Vec<PayloadId>> {
        let slot = self.slot_for_key(item_key);
        let mut ids = Vec::with_capacity(spans.len());
        for &(offset, len) in spans {
            let id = self.alloc_id()?;
            self.regions.insert(id, Region { slot, offset, len });
            ids.push(id);
        }
        Ok(ids)
    }

    pub(crate) fn key_for_slot(&self, slot: u64) -> Option<&str> {
        if slot == 0 {
            return None;
        }
        self.item_paths
            .get(slot as usize)
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
    }

    fn slot_for_key(&mut self, key: &str) -> u64 {
        if let Some(&slot) = self.key_to_slot.get(key) {
            return slot;
        }
        let slot = self.item_paths.len() as u64;
        self.item_paths.push(self.dir.join("items").join(key));
        self.key_to_slot.insert(key.to_owned(), slot);
        slot
    }

    fn alloc_id(&mut self) -> Result<PayloadId> {
        let id = self.next_id;
        self.next_id = self
            .next_id
            .checked_add(1)
            .ok_or(Error::Invalid("payload ID space exhausted"))?;
        Ok(id)
    }

    pub fn region(&self, id: PayloadId) -> Result<Region> {
        self.regions
            .get(&id)
            .copied()
            .ok_or(Error::Invalid("unknown payload ID"))
    }

    pub fn read(&self, region: Region, offset: u64, out: &mut [u8]) -> Result<()> {
        if offset
            .checked_add(out.len() as u64)
            .is_none_or(|end| end > region.len)
        {
            return Err(Error::Invalid("read beyond canonical payload"));
        }
        if out.is_empty() {
            return Ok(());
        }
        let mut cached = self.cached_fd.borrow_mut();
        if cached.as_ref().is_none_or(|(s, _)| *s != region.slot) {
            let path = self
                .item_paths
                .get(region.slot as usize)
                .ok_or(Error::Invalid("unknown item slot"))?;
            let file = File::open(path)?;
            *cached = Some((region.slot, file));
        }
        let (_, file) = cached.as_ref().unwrap();
        file.read_exact_at(out, region.offset + offset)?;
        Ok(())
    }

    pub(crate) fn persist_item(
        &mut self,
        key: &str,
        head: &[u8],
        item_id_bytes: &[u8],
        ids: &[PayloadId],
    ) -> Result<()> {
        let mut region_rows = Vec::with_capacity(ids.len());
        for &id in ids {
            let region = self
                .regions
                .get(&id)
                .copied()
                .ok_or(Error::Invalid("missing region for archive"))?;
            let item_key = self
                .key_for_slot(region.slot)
                .ok_or(Error::Invalid("unarchived local region"))?
                .to_owned();
            region_rows.push((id, item_key, region.offset, region.len));
        }
        let tx = self.catalog.transaction()?;
        for (id, item_key, offset, len) in region_rows {
            tx.execute(
                "INSERT OR IGNORE INTO regions(id, item_key, offset, len) VALUES(?1, ?2, ?3, ?4)",
                params![id, item_key, offset, len],
            )?;
        }
        tx.execute(
            "INSERT OR IGNORE INTO items(key, head, item_id) VALUES(?1, ?2, ?3)",
            params![key, head, item_id_bytes],
        )?;
        for (nth, &id) in ids.iter().enumerate() {
            tx.execute(
                "INSERT OR IGNORE INTO members(key, nth, id) VALUES(?1, ?2, ?3)",
                params![key, nth as u64, id],
            )?;
        }
        tx.commit()?;
        Ok(())
    }

    pub(crate) fn cached(&self, key: &str) -> Result<Option<Vec<PayloadId>>> {
        use rusqlite::OptionalExtension;
        let found = self
            .catalog
            .query_row("SELECT 1 FROM items WHERE key=?1", [key], |_| Ok(()))
            .optional()?
            .is_some();
        if !found {
            return Ok(None);
        }
        let mut stmt = self
            .catalog
            .prepare("SELECT id FROM members WHERE key=?1 ORDER BY nth")?;
        Ok(Some(
            stmt.query_map([key], |r| r.get(0))?
                .collect::<std::result::Result<_, _>>()?,
        ))
    }
}
