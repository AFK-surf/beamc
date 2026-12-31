/- A byte-addressed, little-endian view shared by Mach and both ISAs. -/
import Mathlib.Data.BitVec

namespace BeamcProofs.Sim

abbrev Memory := BitVec 64 → BitVec 8

namespace Memory

def read64 (m : Memory) (p : BitVec 64) : BitVec 64 :=
  m (p + 7) ++ m (p + 6) ++ m (p + 5) ++ m (p + 4) ++
    m (p + 3) ++ m (p + 2) ++ m (p + 1) ++ m p

/-- Zero-extended little-endian loads of one, two and four bytes. -/
def read8 (m : Memory) (p : BitVec 64) : BitVec 64 := (m p).setWidth 64

def read16 (m : Memory) (p : BitVec 64) : BitVec 64 := (m (p + 1) ++ m p).setWidth 64

def read32 (m : Memory) (p : BitVec 64) : BitVec 64 :=
  (m (p + 3) ++ m (p + 2) ++ m (p + 1) ++ m p).setWidth 64

/-- The zero-extended load of `MachOp::LoadIdx` with `size` 1, 2, 4 or 8. -/
def readSized (m : Memory) (p : BitVec 64) : Nat → BitVec 64
  | 1 => m.read8 p
  | 2 => m.read16 p
  | 4 => m.read32 p
  | _ => m.read64 p

def write64 (m : Memory) (p value : BitVec 64) : Memory :=
  (List.range 8).foldl
    (fun bytes i => Function.update bytes (p + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)) m

end Memory

end BeamcProofs.Sim
