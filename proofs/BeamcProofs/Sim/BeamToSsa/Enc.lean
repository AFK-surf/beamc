/-
  The frame-stack encoding round-trips, and `unwindK` is `Beam.unwind` with the number of
  dropped return points.
-/
import BeamcProofs.Sim.BeamToSsa.Defs

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec

theorem decList_encList : ∀ l : List Val, decList (encList l) = some l
  | [] => rfl
  | v :: l => by simp [encList, decList, decList_encList l]

theorem mapM_decOpt : ∀ l : List (Option Val), l.mapM (decOpt ∘ encOpt) = some l
  | [] => rfl
  | none :: l => by simp [encOpt, decOpt, mapM_decOpt l]
  | some v :: l => by simp [encOpt, decOpt, mapM_decOpt l]

theorem mapM_decNat : ∀ l : List Nat,
    l.mapM (decNat ∘ fun (h : Nat) => Val.int (h : Int)) = some l
  | [] => rfl
  | h :: l => by simp [decNat, mapM_decNat l]

theorem decFrame_encFrame (fr : Beam.Frame) : decFrame (encFrame fr) = some fr := by
  simp only [encFrame, decFrame, decList_encList, Option.bind_eq_bind, Option.bind_some,
    List.mapM_map, mapM_decOpt, mapM_decNat]
  rfl

theorem mapM_decFrame : ∀ l : List Beam.Frame, l.mapM (decFrame ∘ encFrame) = some l
  | [] => rfl
  | f :: l => by simp [decFrame_encFrame, mapM_decFrame l]

@[simp] theorem decF_encF (fs : List Beam.Frame) : decF (encF fs) = some fs := by
  simp [decF, encF, decList_encList, mapM_decFrame]

theorem unwind_eq : ∀ (fs : List Beam.Frame) (cs : List Beam.Cont),
    Beam.unwind fs cs = (unwindK fs).map fun p => (p.1, p.2.1, cs.drop p.2.2)
  | [], _ => rfl
  | f :: fs, cs => by
    unfold Beam.unwind unwindK
    cases f.handlers with
    | cons h hs => rfl
    | nil =>
      simp only
      rw [unwind_eq fs cs.tail]
      cases unwindK fs with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        congr 2
        cases cs <;> simp

@[simp] theorem primSem_code (code : Beam.Code) (o : Op) (args : List Val) :
    primSem code o.code args = opSem code o args := by
  simp [primSem, Op.decode_code]

end BeamcProofs.Sim.BeamToSsa
