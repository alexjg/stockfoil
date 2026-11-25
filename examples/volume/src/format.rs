use crate::{Error, Region, Result, Spool};

pub const BLOCK_BYTES: usize = 64 * 1024;
pub const FORMAT: &str = "stockfoil/volume/v1";

/// Canonical payload: count, increasing u64 block indices, full block contents.
/// Parsing is two bounded scans of the header, never an array of all blocks.
#[derive(Clone, Copy)]
pub(crate) struct BlockWrite {
    pub region: Region,
    pub count: u64,
}
impl BlockWrite {
    pub fn parse(spool: &Spool, region: Region, volume_blocks: u64) -> Result<Self> {
        if region.len < 8 {
            return Err(Error::Invalid("short block-map header"));
        }
        let mut word = [0; 8];
        spool.read(region, 0, &mut word)?;
        let count = u64::from_le_bytes(word);
        let expected = count
            .checked_mul(8 + BLOCK_BYTES as u64)
            .and_then(|n| n.checked_add(8));
        if expected != Some(region.len) || count > volume_blocks {
            return Err(Error::Invalid("invalid block-map length/count"));
        }
        let write = Self { region, count };
        let mut previous = None;
        for nth in 0..count {
            let block = write.block(spool, nth)?;
            if block >= volume_blocks || previous.is_some_and(|p| p >= block) {
                return Err(Error::Invalid(
                    "block indices out of range or not increasing",
                ));
            }
            previous = Some(block);
        }
        Ok(write)
    }
    pub fn block(self, spool: &Spool, nth: u64) -> Result<u64> {
        let mut word = [0; 8];
        spool.read(self.region, 8 + nth * 8, &mut word)?;
        Ok(u64::from_le_bytes(word))
    }
    pub fn read(self, spool: &Spool, nth: u64, out: &mut [u8; BLOCK_BYTES]) -> Result<()> {
        if nth >= self.count {
            return Err(Error::Invalid("block ordinal beyond payload"));
        }
        spool.read(
            self.region,
            8 + self.count * 8 + nth * BLOCK_BYTES as u64,
            out,
        )
    }
}
