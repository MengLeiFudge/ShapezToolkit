//! 原生有线编译与回放共用的本地库。

#[path = "_native_parallel.rs"]
mod parallel;
#[path = "_native_placement.rs"]
mod placement;
#[path = "_native_replay.rs"]
mod replay;
#[path = "_native_router.rs"]
mod router;
#[path = "_native_shapes.rs"]
mod shapes;
#[path = "_native_wiring.rs"]
mod wiring;

#[unsafe(no_mangle)]
pub extern "C" fn shapez_native_abi() -> u32 {
    2
}
