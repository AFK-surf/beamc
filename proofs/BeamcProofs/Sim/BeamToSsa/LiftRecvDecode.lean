import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! Decoding the `receive` family (G4): which bytecode instruction the reference front end lowered
to a receive-family source instruction.

`lowerSource ctx pc ins = some (.reference i :: rest)` with `i` one of the receive-family reference
instructions (`recvReference`) fixes the opcode, the operand shape and the operand decoding
(`Decoded`). The lowering is a single piece, except `loop_rec_end` (24), whose first piece is
`recvNext` followed by its `jump`. Every other arm of the front end produces no receive-family
instruction (`NoRecv`). Same shape as #1267's `LiftTryDecode`. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecvDecode

open Aeneas Aeneas.Std beamc_core beam
open Spec
open FullMachine hiding callLocal callExt
open BeamcProofs.Frontend
open private lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes callLocal callExt typeTest arithmetic
  from BeamcProofs.Frontend.DecodeInstructions

/-- The receive-family primitives. -/
def recvPrim : Prim → Bool
  | .send | .removeMessage | .loopRec | .recvNext | .recvTimeout
  | .recvMarkerReserve | .recvMarkerBind | .recvMarkerUse | .recvMarkerClear => true
  | _ => false

/-- The receive-family reference instructions. -/
def recvReference : FullBeam.Instr → Bool
  | .wait _ | .waitTimeout .. => true
  | .exec op _ _ _ => recvPrim op
  | _ => false

/-- The bytecode instruction behind a receive-family reference instruction. -/
inductive Decoded (ctx : Context) : Nat → List BeamArg → FullBeam.Instr → Prop
  | send : Decoded ctx 20 [] (.exec .send [.reg 0, .reg 1] [0])
  | remove : Decoded ctx 21 [] (.exec .removeMessage [] [])
  | timeout : Decoded ctx 22 [] (.exec .recvTimeout [] [])
  | loopRec {f d : BeamArg} {dst fail : Nat} :
      register d = some dst → ctx.jumpTarget f = some fail →
      Decoded ctx 23 [f, d] (.exec .loopRec [] [dst] (some fail))
  | recvEnd {l : BeamArg} {target : Nat} :
      ctx.jumpTarget l = some target → Decoded ctx 24 [l] (.exec .recvNext [] [])
  | wait {r : BeamArg} {resume : Nat} : ctx.jumpTarget r = some resume → Decoded ctx 25 [r] (.wait resume)
  | waitTimeout {r d : BeamArg} {resume : Nat} {src : FullBeam.Src} :
      ctx.jumpTarget r = some resume → ctx.src d = some src → Decoded ctx 26 [r, d] (.waitTimeout resume src)
  | markerBind {m r : BeamArg} {x y : FullBeam.Src} :
      ctx.src m = some x → ctx.src r = some y → Decoded ctx 173 [m, r] (.exec .recvMarkerBind [x, y] [])
  | markerClear {r : BeamArg} {x : FullBeam.Src} :
      ctx.src r = some x → Decoded ctx 174 [r] (.exec .recvMarkerClear [x] [])
  | markerReserve {d : BeamArg} {dst : Nat} :
      register d = some dst → Decoded ctx 175 [d] (.exec .recvMarkerReserve [] [dst])
  | markerUse {r : BeamArg} {x : FullBeam.Src} :
      ctx.src r = some x → Decoded ctx 176 [r] (.exec .recvMarkerUse [x] [])

/-- No outcome of the lowering is a receive-family instruction. -/
def NoRecv (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → recvReference i = false

theorem noRecv_none : NoRecv none := by
  intro i h
  cases h

theorem noRecv_some {i : FullBeam.Instr} (h : recvReference i = false) : NoRecv (some i) := by
  intro j hj
  cases hj
  exact h

theorem noRecv_bind {α : Type} {x : Option α} {f : α → Option FullBeam.Instr}
    (h : ∀ a, NoRecv (f a)) : NoRecv (x >>= f) := by
  intro i hi
  cases x with
  | none => cases hi
  | some a => exact h a i hi

theorem noRecv_orElse {a b : Option FullBeam.Instr} (ha : NoRecv a) (hb : NoRecv b) :
    NoRecv (a <|> b) := by
  intro i hi
  cases a with
  | none => exact hb i hi
  | some x => exact ha i hi

theorem orElse_tagged {a b : Option FullBeam.Instr} {i : FullBeam.Instr} (na : NoRecv a)
    (h : (a <|> b) = some i) (tagged : recvReference i = true) : b = some i := by
  cases a with
  | none => exact h
  | some x =>
    cases h
    rw [na _ rfl] at tagged
    cases tagged

theorem NoRecv.contra {o : Option FullBeam.Instr} {i : FullBeam.Instr} (n : NoRecv o) (h : o = some i)
    (tagged : recvReference i = true) : False := by
  rw [n i h] at tagged
  cases tagged

theorem arithmetic_getD (modName funName : String) (modAtom funAtom : Nat) :
    recvPrim ((arithmetic modName funName).getD (.callBif modAtom funAtom)) = false := by
  unfold arithmetic
  split
  · rfl
  · split <;> rfl

theorem createExternal_recvPrim (ctx : Context) (modAtom nameAtom : Nat) (keys : List Nat) :
    recvPrim (ctx.createExternal modAtom nameAtom keys) = false := by
  unfold Context.createExternal
  split <;> rfl

/-- Closes `NoRecv e` for an arm built from binds, matches, conditionals and non-try results. -/
macro "no_recv" : tactic => `(tactic| repeat (first
  | exact noRecv_none
  | (apply noRecv_some; rfl)
  | (apply noRecv_some; exact arithmetic_getD _ _ _ _)
  | (apply noRecv_some; exact createExternal_recvPrim _ _ _ _)
  | (apply noRecv_bind; intro _)
  | (apply noRecv_orElse)
  | split
  | (dsimp only)))

theorem noRecv_lowerBif (ctx : Context) (fail : Option Nat) (i : U64) (args : List BeamArg)
    (dst : BeamArg) : NoRecv (lowerBif ctx fail i args dst) := by
  unfold lowerBif
  no_recv

theorem noRecv_callLocal (ctx : Context) (arity : U64) (targetArg : BeamArg) (mode : CallMode) :
    NoRecv (callLocal ctx arity targetArg mode) := by
  unfold callLocal
  no_recv

theorem noRecv_callExt (ctx : Context) (arity index : U64) (mode : CallMode) :
    NoRecv (callExt ctx arity index mode) := by
  unfold callExt
  no_recv

theorem noRecv_typeTest (ctx : Context) (test : TypeTest) (fail : BeamArg) (args : List BeamArg) :
    NoRecv (typeTest ctx test fail args) := by
  unfold typeTest
  no_recv

theorem noRecv_comparison (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoRecv (lowerComparison ctx op args) := by
  unfold lowerComparison
  no_recv

theorem noRecv_bits (ctx : Context) (op : Nat) (args : List BeamArg) : NoRecv (lowerBits ctx op args) := by
  unfold lowerBits
  no_recv

theorem noRecv_structured (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoRecv (lowerStructured ctx op args) := by
  unfold lowerStructured
  no_recv

theorem noRecv_float (ctx : Context) (op : Nat) (args : List BeamArg) : NoRecv (lowerFloat ctx op args) := by
  unfold lowerFloat
  no_recv

theorem noRecv_bitsExtra (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoRecv (lowerBitsExtra ctx op args) := by
  unfold lowerBitsExtra
  no_recv

theorem noRecv_records (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoRecv (lowerRecords ctx op args) := by
  unfold lowerRecords
  no_recv

theorem noRecv_frameAndTypes (ctx : Context) (op : Nat) (args : List BeamArg) (h22 : op ≠ 22) :
    NoRecv (lowerFrameAndTypes ctx op args) := by
  unfold lowerFrameAndTypes
  repeat (first
    | (exfalso; first | contradiction | omega)
    | exact noRecv_typeTest _ _ _ _
    | exact noRecv_none
    | (apply noRecv_some; rfl)
    | (apply noRecv_bind; intro _)
    | split
    | (dsimp only))

/-- Outside the receive-family opcodes, the single-instruction lowering produces no receive instruction. -/
theorem noRecv_other (ctx : Context) (pc op : Nat) (args : List BeamArg)
    (h20 : op ≠ 20) (h21 : op ≠ 21) (h22 : op ≠ 22) (h23 : op ≠ 23) (h25 : op ≠ 25) (h26 : op ≠ 26)
    (h173 : op ≠ 173) (h174 : op ≠ 174) (h175 : op ≠ 175) (h176 : op ≠ 176) :
    NoRecv (lowerSingle ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals first
    | (exfalso; first | contradiction | omega)
    | (repeat (first
        | exact noRecv_lowerBif _ _ _ _ _
        | exact noRecv_callLocal _ _ _ _
        | exact noRecv_callExt _ _ _ _
        | exact noRecv_none
        | (apply noRecv_some; rfl)
        | (apply noRecv_bind; intro _)
        | (apply noRecv_orElse)
        | exact noRecv_comparison _ _ _
        | exact noRecv_bits _ _ _
        | exact noRecv_structured _ _ _
        | exact noRecv_float _ _ _
        | exact noRecv_bitsExtra _ _ _
        | exact noRecv_records _ _ _
        | exact noRecv_frameAndTypes _ _ _ h22
        | split
        | (dsimp only)))

/-- A receive-family instruction from the single-instruction lowering is decoded. -/
theorem lowerSingle_decoded {ctx : Context} {pc op : Nat} {args : List BeamArg} {i : FullBeam.Instr}
    (h : lowerSingle ctx pc op args = some i) (tagged : recvReference i = true) :
    Decoded ctx op args i := by
  by_cases h20 : op = 20
  · subst h20
    simp only [lowerSingle] at h
    split at h
    · cases h; exact .send
    all_goals cases h
  by_cases h21 : op = 21
  · subst h21
    simp only [lowerSingle] at h
    split at h
    · cases h; exact .remove
    all_goals cases h
  by_cases h22 : op = 22
  · subst h22
    simp only [lowerSingle] at h
    have h1 := orElse_tagged (noRecv_comparison ctx 22 args) h tagged
    have h2 := orElse_tagged (noRecv_bits ctx 22 args) h1 tagged
    have h3 := orElse_tagged (noRecv_structured ctx 22 args) h2 tagged
    have h4 := orElse_tagged (noRecv_float ctx 22 args) h3 tagged
    have h5 := orElse_tagged (noRecv_bitsExtra ctx 22 args) h4 tagged
    have h6 := orElse_tagged (noRecv_records ctx 22 args) h5 tagged
    unfold lowerFrameAndTypes at h6
    split at h6
    all_goals first
      | (cases h6; exact .timeout)
      | (exfalso; simp_all)
      | (exfalso; contradiction)
  by_cases h23 : op = 23
  · subst h23
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨dst, hd, fail, hf, rfl⟩ := h
      exact .loopRec hd hf
    · cases h
  by_cases h25 : op = 25
  · subst h25
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨resume, hr, rfl⟩ := h
      exact .wait hr
    · cases h
  by_cases h26 : op = 26
  · subst h26
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨resume, hr, src, hs, rfl⟩ := h
      exact .waitTimeout hr hs
    · cases h
  by_cases h173 : op = 173
  · subst h173
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .markerBind hx hy
    · cases h
  by_cases h174 : op = 174
  · subst h174
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact .markerClear hx
    · cases h
  by_cases h175 : op = 175
  · subst h175
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨dst, hd, rfl⟩ := h
      exact .markerReserve hd
    · cases h
  by_cases h176 : op = 176
  · subst h176
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact .markerUse hx
    · cases h
  exact (NoRecv.contra (noRecv_other ctx pc op args h20 h21 h22 h23 h25 h26 h173 h174 h175 h176) h
    tagged).elim

/-- A receive-family instruction from the reference front end is decoded, and is the only piece. -/
theorem lowerInstruction_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List FullBeam.Instr} (h : lowerInstruction ctx pc ins = some (i :: rest))
    (tagged : recvReference i = true) :
    Decoded ctx ins.opcode.val ins.args.val i ∧ (rest = [] ∨ ins.opcode.val = 24) := by
  unfold lowerInstruction at h
  generalize hop : ins.opcode.val = op at h ⊢
  generalize ins.args.val = args at h ⊢
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      List.cons.injEq] at h
    obtain ⟨target, ht, rfl, _⟩ := h
    exact ⟨.recvEnd ht, .inr rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      List.cons.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h
    cases tagged
  · simp only [Option.map_eq_some_iff, List.cons.injEq] at h
    obtain ⟨j, lowered, rfl, rfl⟩ := h
    exact ⟨lowerSingle_decoded lowered tagged, .inl rfl⟩

/-- A receive-family reference piece of the source lowering is decoded, and is the only piece. -/
theorem lowerSource_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List LiftGuard.SourceInstruction}
    (h : LiftGuard.lowerSource ctx pc ins = some (.reference i :: rest))
    (tagged : recvReference i = true) :
    Decoded ctx ins.opcode.val ins.args.val i ∧ (rest = [] ∨ ins.opcode.val = 24) := by
  unfold LiftGuard.lowerSource at h
  split at h
  · rename_i instructions lowered
    cases instructions with
    | nil => cases h
    | cons j js =>
      simp only [List.map_cons, Option.some.injEq, List.cons.injEq,
        LiftGuard.SourceInstruction.reference.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨decoded, shape⟩ := lowerInstruction_decoded lowered tagged
      refine ⟨decoded, shape.imp (fun empty => ?_) id⟩
      subst empty
      rfl
  · repeat' split at h
    all_goals simp at h


end BeamcProofs.Sim.BeamToSsa.LiftRecvDecode
