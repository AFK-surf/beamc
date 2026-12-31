import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.VnLane
import BeamcProofs.CertCheck.RegsIn

/-!
# UNBOXED-LANE: a value node the checker marks unboxed is not of the `Term` lane

`gcMach_of_site` / `gcMach_of_barrier` ask it of the walk's value map `vn` (`unbLane`).

* `unboxedLanes_spec`: `unboxed_lanes f` marks `u` exactly when `val_types[u]` is `I64`, `F64` or
  `Bool`.
* `unbLane_vn`: both halves, a marked `Val u` and a raw constant: the node's meaning is its source
  value (`ValLinkV`), which has the lane of its type (`EnvTyped`) or of its constant, and the map's
  lane tag is the value's (`VnLane`).
* `unbLane_of`: the premise in the form the two theorems ask, at a state with the start's
  `unboxed` (`RegsIn.unboxed_run` keeps it along the walk).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.UnboxedLane

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.SsaSym (Env EnvTyped denote valLane)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.GcMachProd (TermNode)
open BeamcProofs.CertCheck.GcStable (ubOf)
open BeamcProofs.CertCheck.CutWalk (ValLinkV)
open BeamcProofs.CertCheck.VnLane (VnLane)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The lanes whose words are raw (`certcheck_mach.rs` `unboxed_lanes`). -/
def rawLane : BeamcCore.Opt.ssa.ValType → Bool
  | .I64 | .F64 | .Bool => true
  | .Term | .RawHeapPtr => false

/-- **`unboxed_lanes`** is `rawLane` of every value's type. -/
theorem unboxedLanes_spec {f : BeamcCore.Opt.ssa.SsaFunction} {v : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.unboxed_lanes f = ok v) :
    v.val = f.val_types.val.map rawLane := by
  unfold certcheck_mach.path_check.unboxed_lanes certcheck_mach.path_check.unboxed_lanes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec Bool × Usize =>
      x.2.val ≤ f.val_types.val.length ∧ x.1.val = (f.val_types.val.take x.2.val).map rawLane)
    (fun y => y.val = f.val_types.val.map rawLane) ?_ ?_ _ _
    ⟨by simp, by simp [alloc.vec.Vec.new]⟩ h
  · rintro ⟨w, i⟩ ⟨w', i'⟩ ⟨hi, hw⟩ hb
    dsimp only at hi hw hb ⊢
    unfold certcheck_mach.path_check.unboxed_lanes_loop.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨t, ht, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, hbt, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨w1, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨hlt, hte⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
      have hbr : b = rawLane t := by
        cases t <;> simp only [Result.ok.injEq] at hbt <;> rw [← hbt] <;> rfl
      have h2 := BeamcProofs.Ssa.add1_ok _ _ hi2
      refine ⟨by omega, ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ hp, hw, h2, List.take_add_one, List.map_append,
        List.getElem?_eq_getElem hlt, hbr, ← hte]
      rfl
    · simp at hb
  · rintro ⟨w, i⟩ y ⟨hi, hw⟩ hb
    dsimp only at hi hw hb ⊢
    unfold certcheck_mach.path_check.unboxed_lanes_loop.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨t, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨w1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp at hb
    · rename_i hn
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hl := alloc.vec.Vec.len_val f.val_types
      simp only [alloc.vec.Vec.length] at hl
      have : f.val_types.val.length ≤ i.val := by scalar_tac
      rw [hw, List.take_of_length_le this]

/-- A marked value has a type of a raw lane. -/
theorem ub_type {f : BeamcCore.Opt.ssa.SsaFunction} {v : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.unboxed_lanes f = ok v) {u : Nat}
    (hu : ubOf (alloc.vec.Vec.deref v) u = true) :
    ∃ t, f.val_types.val[u]? = some t ∧ t ≠ .Term := by
  unfold ubOf at hu
  rw [BeamcProofs.Ssa.deref_val, unboxedLanes_spec h, List.getElem?_map] at hu
  cases ht : f.val_types.val[u]? with
  | none => rw [ht] at hu; simp at hu
  | some t =>
    rw [ht] at hu
    refine ⟨t, rfl, fun e => ?_⟩
    subst e
    simp [rawLane] at hu

/-- A raw constant of the checker's view is that constant. -/
theorem raw_const {n : BeamcCore.Opt.ssa_sym.sym.Node} {w : WNode} (h : ofExtractedLeaf n = w) :
    (∀ k, w = .I64C k → n = .I64C k) ∧ (∀ k, w = .BoolC k → n = .BoolC k) ∧
      (∀ k, w = .F64C k → n = .F64C k) := by
  subst h
  cases n <;> simp only [ofExtractedLeaf, decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted] <;>
    (try split_ifs) <;> simp_all [BeamcProofs.SsaSym.W.ofExtracted]

/-- **UNBOXED-LANE, both halves**, at the walk's value map: `arS` is the source walk's arena, which
grows on from the target walk's (`pre`, which the composition has at every state of the
target walk). -/
theorem unbLane_vn {f : BeamcCore.Opt.ssa.SsaFunction} {vub : alloc.vec.Vec Bool}
    {ar arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    (hub : certcheck_mach.path_check.unboxed_lanes f = ok vub)
    (link : ValLinkV arS arS vn Es) (lane : VnLane vn) (envT : EnvTyped f Es)
    (pre : ar.nodes.val <+: arS.nodes.val)
    {i : Nat} {w : WNode} (hw : (wArena ar)[i]? = some w)
    (hu : unbVal (ubOf (alloc.vec.Vec.deref vub)) w = true) (x : BeamcProofs.Spec.FullVal) :
    vn i ≠ some (.Term, x) := by
  intro hx
  simp only [wArena, List.getElem?_map] at hw
  obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.mp hw
  have hs := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn
  have hlt : i < arS.nodes.val.length := (List.getElem?_eq_some_iff.mp hs).1
  have hd := (link i _ x hlt hx).resolve_right (fun h => by cases h.1)
  have ht := lane i _ x hx
  have ha : (absArena arS)[i]? = some (absNode n) := by
    simp only [absArena, List.getElem?_map, hs, Option.map_some]
  unfold denote at hd
  rw [ha] at hd
  cases w <;> simp only [unbVal, Bool.false_eq_true] at hu
  case Val u =>
    have e := BeamcProofs.CertCheck.BootSrc.ofExtractedLeaf_val_inv he
    subst e
    simp only [absNode] at hd
    obtain ⟨t, hty, hne⟩ := ub_type hub hu
    exact hne ((envT.1 _ t x hty hd).1.symm.trans ht.symm)
  case I64C k =>
    have e := (raw_const he).1 k rfl
    subst e
    simp only [absNode, Option.some.injEq] at hd
    subst hd; cases ht
  case BoolC k =>
    have e := (raw_const he).2.1 k rfl
    subst e
    simp only [absNode, Option.some.injEq] at hd
    subst hd; cases ht
  case F64C k =>
    have e := (raw_const he).2.2 k rfl
    subst e
    simp only [absNode, Option.some.injEq] at hd
    subst hd; cases ht

/-- **`unbLane`** of `gcMach_of_site` / `gcMach_of_barrier` at a state that keeps the start's
`unboxed`: for every environment with the walk's value map. -/
theorem unbLane_of {f : BeamcCore.Opt.ssa.SsaFunction} {vub : alloc.vec.Vec Bool}
    {ar arS : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    (hub : certcheck_mach.path_check.unboxed_lanes f = ok vub) (hst : st.unboxed = vub)
    (link : ValLinkV arS arS vn Es) (lane : VnLane vn) (envT : EnvTyped f Es)
    (pre : ar.nodes.val <+: arS.nodes.val)
    {E : WEnv} (hE : E.valNode = vn) (i : Nat) (w : WNode) (hw : (wArena ar)[i]? = some w)
    (hu : unbVal (BeamcProofs.CertCheck.ApplyGc.ubS st) w = true) :
    ¬ TermNode (wArena ar) E i := by
  rintro ⟨-, x, hx⟩
  rw [hE] at hx
  refine unbLane_vn hub link lane envT pre hw ?_ x hx
  rw [← hst]; exact hu

end BeamcProofs.CertCheck.UnboxedLane
