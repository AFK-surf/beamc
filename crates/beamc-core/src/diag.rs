//! DIAGNOSTICS ONLY (b2 reject-cause census, never merged): the last site that produced each
//! refusal code, plus one extra word per code.
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

pub static LAST: [AtomicU32; 256] = [const { AtomicU32::new(0) }; 256];
pub static EXTRA: [AtomicU64; 256] = [const { AtomicU64::new(0) }; 256];
pub static OPPOS: AtomicU64 = AtomicU64::new(u64::MAX);

pub fn hit(site: u32, c: u8) -> u8 {
    LAST[c as usize].store(site, Ordering::Relaxed);
    c
}
pub fn extra(c: u8, x: u64) {
    EXTRA[c as usize].store(x, Ordering::Relaxed);
}
pub fn reset() {
    let mut i = 0;
    while i < 256 {
        LAST[i].store(0, Ordering::Relaxed);
        EXTRA[i].store(0, Ordering::Relaxed);
        i += 1;
    }
    OPPOS.store(u64::MAX, Ordering::Relaxed);
    POS.store(u64::MAX, Ordering::Relaxed);
    clear_notes();
}
pub fn last(c: u8) -> u32 {
    LAST[c as usize].load(Ordering::Relaxed)
}
pub fn get_extra(c: u8) -> u64 {
    EXTRA[c as usize].load(Ordering::Relaxed)
}
pub static POS: AtomicU64 = AtomicU64::new(u64::MAX);
pub fn pos(b: usize, k: usize) {
    POS.store(((b as u64) << 32) | (k as u64 & 0xFFFF_FFFF), Ordering::Relaxed);
}
pub fn get_pos() -> u64 {
    POS.load(Ordering::Relaxed)
}
pub fn op_pos(p: usize) {
    OPPOS.store(p as u64, Ordering::Relaxed);
}
pub fn get_op_pos() -> u64 {
    OPPOS.load(Ordering::Relaxed)
}

use core::sync::atomic::AtomicU8;
use alloc::string::String;
use crate::ssa_sym::sym::{Arena, Node, NONE};

const W: usize = 1500;
pub static TXT: [[AtomicU8; W]; 8] = [const { [const { AtomicU8::new(0) }; W] }; 8];

pub fn note(slot: usize, s: &str) {
    let b = s.as_bytes();
    let mut i = 0;
    while i < W {
        TXT[slot][i].store(if i < b.len() { b[i] } else { 0 }, Ordering::Relaxed);
        i += 1;
    }
}
pub fn get_note(slot: usize) -> String {
    let mut v = alloc::vec::Vec::new();
    let mut i = 0;
    while i < W {
        let c = TXT[slot][i].load(Ordering::Relaxed);
        if c == 0 {
            break;
        }
        v.push(c);
        i += 1;
    }
    String::from_utf8_lossy(&v).into_owned()
}
pub fn clear_notes() {
    let mut s = 0;
    while s < 8 {
        TXT[s][0].store(0, Ordering::Relaxed);
        s += 1;
    }
}
/// A short rendering of node `x` (depth-limited).
pub fn show(ar: &Arena, x: u32, d: u32) -> String {
    if x == NONE {
        return String::from("NONE");
    }
    if d == 0 {
        return String::from("..");
    }
    let s = |y: u32| show(ar, y, d - 1);
    match ar.get(x) {
        Node::Op(o, a, b) => alloc::format!("Op{}({},{})", o, s(a), if b == NONE { String::from("-") } else { s(b) }),
        Node::Fails(o, a, b) => alloc::format!("Fails{}({},{})", o, s(a), if b == NONE { String::from("-") } else { s(b) }),
        Node::Add(a, b) => alloc::format!("Add({},{})", s(a), s(b)),
        Node::Sub(a, b) => alloc::format!("Sub({},{})", s(a), s(b)),
        Node::And(a, b) => alloc::format!("And({},{})", s(a), s(b)),
        Node::Or(a, b) => alloc::format!("Or({},{})", s(a), s(b)),
        Node::Xor(a, b) => alloc::format!("Xor({},{})", s(a), s(b)),
        Node::Mul(a, b) => alloc::format!("Mul({},{})", s(a), s(b)),
        Node::Shift(k, a, n) => alloc::format!("Sh{}({},{})", k, s(a), n),
        Node::Load(a, e) => alloc::format!("Load({},e{})", s(a), e),
        Node::SetCC(c, a, b) => alloc::format!("SetCC{}({},{})", c, s(a), s(b)),
        Node::Opaque(k, a, b) => alloc::format!("Opq{}({},{})", k, if a == NONE { String::from("-") } else { s(a) }, if b == NONE { String::from("-") } else { s(b) }),
        n => alloc::format!("{:?}", n),
    }
}
