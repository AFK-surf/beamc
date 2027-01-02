//! Use a logical downward-growing SP. A tail call may replace an empty
//! chunk and ordinary returns may retire it before reaching a marked slot.
//! Neither operation moves the actual caller or changes its logical depth.
use super::*;
use beamc_wasm_abi::FrameHeader;
use crate::program;

pub(crate) fn on_resume(p: &mut Process) {
    let Some(stack) = &p.stack else { return };
    let depth = stack.live_bytes(p.ctx.saved_sp());
    if depth < M || p.ctx.reds_left.get() <= 0 {
        return;
    }
    let pos = usize::MAX - depth;
    account(p, pos);
    if boundary(p).saturating_sub(pos) >= M {
        place(p, pos, 1, M);
    }
}

// The GC walker already follows prev_sp and skips synthetic links. Only
// real callers have a return index. The top frame may be a reduction retry
// or a tail resolver whose continuation is never used.
fn place(p: &mut Process, pos: usize, steps: usize, gap: usize) -> usize {
    let end = boundary(p);
    let mut cfa = pos;
    let mut walked = 0;
    let mut target = None;
    super::super::walk_site_frames(p, |_, site, sp| {
        if walked == steps {
            let ret = program::return_desc(site).expect("Wasm caller without return ABI");
            target = Some((sp as *mut FrameHeader, ret.mark));
            return false;
        }
        walked += 1;
        cfa += site.frame_bytes as usize;
        end.saturating_sub(cfa) >= gap
    });
    if let Some((slot, entry)) = target {
        // The walker checked the frame bounds. The process is suspended
        // or in the typed return adapter, with no other owner.
        let pc = unsafe { (*slot).continuation };
        assert_ne!(pc, entry);
        register(p, Mark { cfa, pc: pc as usize }, pos);
        unsafe { (*slot).continuation = entry };
    }
    walked
}

// A data relocation keeps existing Wasm function indices unchanged.
#[no_mangle]
static beamrt_wasm_return_mark: unsafe extern "C" fn(*mut ProcessCtx, u32) -> *mut u64 = hit;

unsafe extern "C" fn hit(ctx: *mut ProcessCtx, sp: u32) -> *mut u64 {
    let p = unsafe { crate::process::from_ctx(ctx) };
    let marks = p.return_marks.as_mut().unwrap();
    let mark = marks.stack.pop().expect("unregistered Wasm return mark");
    let depth = p.stack.as_ref().unwrap().live_bytes(sp as usize);
    assert_eq!(mark.cfa, usize::MAX - depth);
    let header = unsafe { &mut *(sp as *mut FrameHeader) };
    let site = program::site_desc(header.site as usize).unwrap();
    let ret = program::return_desc(site).unwrap();
    assert_eq!(header.continuation, ret.mark);
    header.continuation = mark.pc as u32;
    p.ctx.set_saved_sp(sp as usize);
    p.ctx.set_saved_pc(beamc_wasm_abi::site_id(header.site) as usize);
    p.ctx.reds_left.set(p.ctx.reds_left.get().saturating_sub(marks.settle(mark.cfa)));
    if boundary(p) - mark.cfa > D {
        let walked = place(p, mark.cfa, K, D + 1);
        p.ctx.reds_left.set(p.ctx.reds_left.get().saturating_sub(reds_for_ns(walked as u64 * LOOKUP_NS)));
    }
    if p.ctx.reds_left.get() > 0 {
        return core::ptr::null_mut();
    }
    let marks = p.return_marks.as_mut().unwrap();
    marks.results.resize(ret.slots as usize, 0);
    marks.pending = Some(ret);
    p.yield_reason = Y_YIELD;
    marks.results.as_mut_ptr()
}
