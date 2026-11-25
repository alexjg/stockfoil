use crate::scenarios::MemoryMeasurement;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

#[derive(Clone, Copy, Debug, Default)]
struct AllocationStats {
    current_bytes: usize,
    peak_bytes: usize,
    alloc_count: u64,
    total_allocated_bytes: u64,
}

thread_local! {
    static STATS: Cell<AllocationStats> = const {
        Cell::new(AllocationStats {
            current_bytes: 0,
            peak_bytes: 0,
            alloc_count: 0,
            total_allocated_bytes: 0,
        })
    };
}

struct TrackingAllocator;

#[global_allocator]
static GLOBAL_ALLOCATOR: TrackingAllocator = TrackingAllocator;

unsafe impl GlobalAlloc for TrackingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record_alloc(0, layout.size(), true);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        record_alloc(layout.size(), 0, false);
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record_alloc(0, layout.size(), true);
        }
        pointer
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_pointer = unsafe { System.realloc(pointer, layout, new_size) };
        if !new_pointer.is_null() {
            record_alloc(layout.size(), new_size, true);
        }
        new_pointer
    }
}

fn record_alloc(old_size: usize, new_size: usize, is_alloc: bool) {
    let _ = STATS.try_with(|cell| {
        let mut stats = cell.get();
        stats.current_bytes = stats
            .current_bytes
            .saturating_sub(old_size)
            .saturating_add(new_size);
        stats.peak_bytes = stats.peak_bytes.max(stats.current_bytes);
        if is_alloc {
            stats.alloc_count = stats.alloc_count.saturating_add(1);
            stats.total_allocated_bytes =
                stats.total_allocated_bytes.saturating_add(new_size as u64);
        }
        cell.set(stats);
    });
}

fn allocation_stats() -> AllocationStats {
    STATS.try_with(Cell::get).unwrap_or_default()
}

fn reset_peak() {
    let _ = STATS.try_with(|cell| {
        let mut stats = cell.get();
        stats.peak_bytes = stats.current_bytes;
        cell.set(stats);
    });
}

/// Measure heap bytes requested by allocations on the current thread.
///
/// `steady_bytes` is measured while the returned value is still alive.
/// Allocations made by setup before this call are excluded.
pub fn measure<F, Output>(commits: Option<u64>, operation: F) -> MemoryMeasurement
where
    F: FnOnce() -> Output,
{
    let before = allocation_stats();
    reset_peak();

    let output = operation();
    std::hint::black_box(&output);

    let after = allocation_stats();
    let measurement = MemoryMeasurement {
        peak_bytes: after.peak_bytes.saturating_sub(before.current_bytes) as u64,
        steady_bytes: after.current_bytes.saturating_sub(before.current_bytes) as u64,
        alloc_count: after.alloc_count.saturating_sub(before.alloc_count),
        total_allocated_bytes: after
            .total_allocated_bytes
            .saturating_sub(before.total_allocated_bytes),
        commits,
        peak_rss_bytes: None,
    };
    drop(output);
    measurement
}

/// Read the current process's OS high-water mark RSS in bytes.
pub fn current_peak_rss_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            for line in status.lines() {
                if let Some(rest) = line.strip_prefix("VmHWM:") {
                    let kib = rest.split_whitespace().next()?.parse::<u64>().ok()?;
                    return Some(kib * 1024);
                }
            }
        }
    }
    #[cfg(unix)]
    {
        let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
        let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
        if rc == 0 {
            let usage = unsafe { usage.assume_init() };
            let raw = u64::try_from(usage.ru_maxrss).ok()?;
            #[cfg(target_os = "macos")]
            {
                return Some(raw);
            }
            #[cfg(not(target_os = "macos"))]
            {
                return Some(raw * 1024);
            }
        }
        None
    }
    #[cfg(not(unix))]
    {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{current_peak_rss_bytes, measure};

    #[test]
    fn measures_peak_steady_and_alloc_counts() {
        let m = measure(Some(10), || {
            let retained = Vec::<u8>::with_capacity(4_096);
            {
                let temp = Vec::<u8>::with_capacity(8_192);
                std::hint::black_box(&temp);
            }
            retained
        });

        assert!(m.peak_bytes >= 12_288, "{m:?}");
        assert!(m.steady_bytes >= 4_096, "{m:?}");
        assert!(m.steady_bytes < m.peak_bytes, "{m:?}");
        assert!(m.alloc_count >= 2, "{m:?}");
        assert!(m.total_allocated_bytes >= 12_288, "{m:?}");
        assert_eq!(m.commits, Some(10));
    }

    #[cfg(unix)]
    #[test]
    fn reads_process_peak_rss() {
        let rss = current_peak_rss_bytes();
        assert!(rss.is_some_and(|bytes| bytes > 0), "{rss:?}");
    }
}
