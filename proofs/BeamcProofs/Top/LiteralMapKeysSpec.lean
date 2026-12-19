import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals
import BeamcProofs.Opt.Extracted.CoreToFullSsaPool

/-! # Literal map keys, the value side (`FULLREPR-MAP-WF`, its literal-area half)

`FullRepr.flatMap` (`Sim/FullRepr.lean`) takes `ks.Nodup`: a map holds one binding per key, and for
a literal map that is owed by the compiler's literal area. The narrow check `map_keys_distinct`
(`ssa/program.rs`, inside `first_wide_pool_node`) refuses a literal map two of whose keys may be the
same value. This file is the value side the check is proved against:

* `eraseMaps`: a value with every map's bindings erased. Two values that differ only inside maps (in
  particular in the order of a map's bindings, which `FullVal.canonPairs` forgets) erase to the same
  value, so `(keys.map eraseMaps).Nodup` gives `keys.Nodup` both in the pool's order and after the
  maps are made canonical (`eraseMaps_nodup_of`).
* the inversions of `literalNodeSpec` by the constructor of its value, which the check's step reads.
-/

namespace BeamcProofs.Top.LiteralMapKeys

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- Every map's bindings erased: a map is `.map []`, tuples and lists are erased elementwise, every
other value is itself (a literal holds no record nor closure environment, `PoolNodeOk`). -/
def eraseMaps : FullVal → FullVal
  | .tuple es => .tuple (es.attach.map fun ⟨e, _⟩ => eraseMaps e)
  | .cons h t => .cons (eraseMaps h) (eraseMaps t)
  | .map _ => .map []
  | v => v

theorem eraseMaps_tuple (es : List FullVal) : eraseMaps (.tuple es) = .tuple (es.map eraseMaps) := by
  rw [eraseMaps]
  congr 1
  apply List.ext_getElem <;> simp

/-- `(keys.map eraseMaps).Nodup` gives `keys.Nodup`, and the same of `keys.map f` for every `f` that
keeps the erasure of each key (a canonicalization of maps). -/
theorem eraseMaps_nodup_of {keys : List FullVal} (f : FullVal → FullVal)
    (keep : ∀ v ∈ keys, eraseMaps (f v) = eraseMaps v) (nd : (keys.map eraseMaps).Nodup) :
    (keys.map f).Nodup := by
  have : (keys.map f).map eraseMaps = keys.map eraseMaps := by
    rw [List.map_map]
    exact List.map_congr_left (fun v hv => keep v hv)
  exact List.Nodup.of_map eraseMaps (this ▸ nd)

/-! ## Inversions of the erasure -/

theorem eraseMaps_eq_int {v : FullVal} {n : Int} (h : eraseMaps v = .int n) : v = .int n := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_atom {v : FullVal} {n : Nat} (h : eraseMaps v = .atom n) : v = .atom n := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_nil {v : FullVal} (h : eraseMaps v = .nil) : v = .nil := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_floatBits {v : FullVal} {b : UInt64} (h : eraseMaps v = .floatBits b) :
    v = .floatBits b := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_bitstring {v : FullVal} {s : BitSlice} (h : eraseMaps v = .bitstring s) :
    v = .bitstring s := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_fn {v : FullVal} {t : FunRef} {env : List FullVal}
    (h : eraseMaps v = .fn t env) : v = .fn t env := by
  cases v <;> simp_all [eraseMaps]

theorem eraseMaps_eq_tuple {v : FullVal} {es : List FullVal} (h : eraseMaps v = .tuple es) :
    ∃ ds, v = .tuple ds ∧ ds.map eraseMaps = es := by
  cases v with
  | tuple ds => rw [eraseMaps_tuple] at h; cases h; exact ⟨ds, rfl, rfl⟩
  | _ => simp_all [eraseMaps]

theorem eraseMaps_eq_cons {v : FullVal} {a b : FullVal} (h : eraseMaps v = .cons a b) :
    ∃ x y, v = .cons x y ∧ eraseMaps x = a ∧ eraseMaps y = b := by
  cases v with
  | cons x y => simp only [eraseMaps, FullVal.cons.injEq] at h; exact ⟨x, y, rfl, h.1, h.2⟩
  | tuple ds => rw [eraseMaps_tuple] at h; cases h
  | _ => simp_all [eraseMaps]

theorem eraseMaps_eq_map {v : FullVal} {es : List (FullVal × FullVal)} (h : eraseMaps v = .map es) :
    ∃ ds, v = .map ds := by
  cases v with
  | map ds => exact ⟨ds, rfl⟩
  | tuple ds => rw [eraseMaps_tuple] at h; cases h
  | _ => simp_all [eraseMaps]

end BeamcProofs.Top.LiteralMapKeys
