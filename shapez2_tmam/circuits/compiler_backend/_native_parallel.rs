//! 有序原生分块。归约留在调用线程，Windows 工作者固定到不同物理 P 核。

use std::sync::atomic::{AtomicUsize, Ordering};

static PEAK: AtomicUsize = AtomicUsize::new(1);

#[unsafe(no_mangle)]
pub extern "C" fn shapez_parallel_peak_workers() -> usize {
    PEAK.load(Ordering::Relaxed)
}

#[cfg(windows)]
mod windows {
    use std::ffi::c_void;
    use std::sync::OnceLock;

    const BELOW_NORMAL_PRIORITY_CLASS: u32 = 0x4000;
    type Handle = *mut c_void;

    #[repr(C)]
    struct GroupAffinity {
        mask: usize,
        group: u16,
        reserved: [u16; 3],
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetLogicalProcessorInformationEx(relation: u32, data: *mut u8, size: *mut u32) -> i32;
        fn GetCurrentProcess() -> Handle;
        fn GetCurrentThread() -> Handle;
        fn GetThreadGroupAffinity(thread: Handle, affinity: *mut GroupAffinity) -> i32;
        fn GetProcessAffinityMask(process: Handle, mask: *mut usize, system: *mut usize) -> i32;
        fn SetThreadAffinityMask(thread: Handle, mask: usize) -> usize;
        fn GetPriorityClass(process: Handle) -> u32;
        fn SetPriorityClass(process: Handle, priority: u32) -> i32;
    }

    fn read_cores() -> Option<Vec<(u8, u16, usize)>> {
        let mut size = 0;
        unsafe { GetLogicalProcessorInformationEx(0, std::ptr::null_mut(), &mut size) };
        if size == 0 {
            return None;
        }
        // 缓冲区沿机器字对齐，解析时按 Win32 的记录长度推进。
        let mut data = vec![0usize; (size as usize).div_ceil(size_of::<usize>())];
        let address = data.as_mut_ptr().cast();
        if unsafe { GetLogicalProcessorInformationEx(0, address, &mut size) } == 0 {
            return None;
        }
        let mut tail = unsafe { std::slice::from_raw_parts(address, size as usize) };
        let mut cores = Vec::new();
        while !tail.is_empty() {
            let stride = u32::from_le_bytes(tail.get(4..8)?.try_into().ok()?) as usize;
            let row = tail.get(..stride)?;
            let efficiency = *row.get(9)?;
            let count = u16::from_le_bytes(row.get(30..32)?.try_into().ok()?);
            let affinities = row.get(32..32 + usize::from(count) * size_of::<GroupAffinity>())?;
            for mask in affinities.chunks_exact(size_of::<GroupAffinity>()) {
                let width = size_of::<usize>();
                let bits = usize::from_le_bytes(mask[..width].try_into().ok()?);
                let group = u16::from_le_bytes(mask[width..width + 2].try_into().ok()?);
                cores.push((efficiency, group, bits));
            }
            tail = tail.get(stride..)?;
        }
        Some(cores)
    }

    pub fn masks(limit: usize) -> Option<Vec<usize>> {
        static CORES: OnceLock<Option<Vec<(u8, u16, usize)>>> = OnceLock::new();
        let cores = CORES.get_or_init(read_cores).as_ref()?;
        let mut group = GroupAffinity {
            mask: 0,
            group: 0,
            reserved: [0; 3],
        };
        let (mut process_mask, mut system) = (0, 0);
        if unsafe { GetThreadGroupAffinity(GetCurrentThread(), &mut group) } == 0
            || unsafe {
                GetProcessAffinityMask(GetCurrentProcess(), &mut process_mask, &mut system)
            } == 0
        {
            return None;
        }
        let fastest = cores.iter().map(|core| core.0).max()?;
        let masks: Vec<_> = cores
            .iter()
            .filter(|core| core.0 == fastest && core.1 == group.group)
            .map(|core| core.2)
            .collect();
        let reserve = masks.len().div_ceil(5).max(1);
        Some(
            masks
                .iter()
                .take(masks.len().saturating_sub(reserve))
                .map(|mask| mask & process_mask)
                .filter(|&mask| mask != 0)
                .take(limit)
                .collect(),
        )
    }

    pub struct Schedule(u32, usize);

    impl Schedule {
        pub fn enter(mask: usize) -> Option<Self> {
            let process = unsafe { GetCurrentProcess() };
            let priority = unsafe { GetPriorityClass(process) };
            if priority == 0
                || unsafe { SetPriorityClass(process, BELOW_NORMAL_PRIORITY_CLASS) } == 0
            {
                return None;
            }
            let prior = unsafe { SetThreadAffinityMask(GetCurrentThread(), mask) };
            if prior == 0 {
                unsafe { SetPriorityClass(process, priority) };
                return None;
            }
            Some(Self(priority, prior))
        }
    }

    impl Drop for Schedule {
        fn drop(&mut self) {
            unsafe {
                SetThreadAffinityMask(GetCurrentThread(), self.1);
                SetPriorityClass(GetCurrentProcess(), self.0);
            }
        }
    }

    pub fn pin(mask: usize) -> bool {
        unsafe { SetThreadAffinityMask(GetCurrentThread(), mask) != 0 }
    }
}

// 每块结果有独立所有权。按创建顺序 join，保留后续排序的确定性。
pub fn ordered_chunks<T: Send, R: Send>(items: &[T], evaluate: impl Fn(&[T]) -> R + Sync) -> Vec<R>
where
    T: Sync,
{
    #[cfg(windows)]
    {
        let limit = match std::env::var("SHAPEZ_WORKERS").as_deref() {
            Ok("auto") | Err(_) => usize::MAX,
            Ok(value) => value.parse().unwrap_or(1),
        };
        if limit > 1
            && items.len() > 1
            && let Some(masks) = windows::masks(limit.min(items.len()))
            && masks.len() > 1
            && let Some(_schedule) =
                windows::Schedule::enter(masks.iter().fold(0, |mask, core| mask | core))
        {
            let chunks = items.len().div_ceil(masks.len());
            let parts = std::thread::scope(|scope| {
                let evaluate = &evaluate;
                let workers: Vec<_> = items
                    .chunks(chunks)
                    .zip(masks)
                    .map(|(chunk, mask)| {
                        scope.spawn(move || windows::pin(mask).then(|| evaluate(chunk)))
                    })
                    .collect();
                workers
                    .into_iter()
                    .map(|worker| worker.join().expect("并行布板评分中断"))
                    .collect::<Option<Vec<_>>>()
            });
            if let Some(parts) = parts {
                PEAK.fetch_max(parts.len(), Ordering::Relaxed);
                return parts;
            }
        }
    }
    vec![evaluate(items)]
}
