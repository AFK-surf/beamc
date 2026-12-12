import BeamcProofs.RouteB.BlockFloat

/-!
# Cut engine: one side's rows against the lowered code

The cut-point validator (`opt_verify::sim`) runs each side of a path symbolically: an
environment maps the values the path has defined to symbols of one arena; a value the path has
not defined has a *fallback* symbol (`f`: its constant or `Val(u)`, its value at the start cut;
`g`: its constant, its invariant entry, or `f`'s value of the same id). `EnvInv` says the
registers hold what the environment and the fallbacks say. Under it the operand symbols of a
row denote its operand registers (`EnvInv.args`), and every row class the engine runs without
pairing keeps it:

* a floating row (`Pure`, or `Fallible` with an exit) that does not fail writes its symbol's
  denotation (`float_row`); one that fails jumps to its exit block;
* a raising row whose failure predicate denotes `false` (a guarded row) writes its symbol's
  denotation (`guarded_row`);
* a marker steps on (`InstrSound`'s `.marker` case).
-/

namespace BeamcProofs.RouteB.Cut

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective instr blockPc Link instrOperands)
open BeamcProofs.RouteB (SymCall FloatShape setEnv wf_of_prefix argsDenote_prefix)

variable {World : Type}

/-- The symbol of value `v`: its environment entry, else a fallback symbol. -/
def SymAt (env : Nat → Option Nat) (fallback : Nat → Nat → Prop) (v s : Nat) : Prop :=
  match env v with
  | some s' => s = s'
  | none => fallback v s

/-- **One side's symbolic invariant**: every symbol of a value of `f` denotes its register. -/
def EnvInv (ar : Arena) (E : Env) (f : ssa.SsaFunction) (entry : List ssa.ValId)
    (env : Nat → Option Nat) (fallback : Nat → Nat → Prop) (regs : RegFile) : Prop :=
  ∀ (v : ssa.ValId) s, v.val < f.val_types.val.length → SymAt env fallback v.val s →
    regs (slot entry v) = denote ar E s

theorem EnvInv.args {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {env : Nat → Option Nat} {fallback : Nat → Nat → Prop} {regs : RegFile}
    (inv : EnvInv ar E f entry env fallback regs) :
    ∀ {uses : List ssa.ValId} {syms : List Nat},
      List.Forall₂ (fun u s => u.val < f.val_types.val.length ∧ SymAt env fallback u.val s)
        uses syms →
      ArgsDenote ar E entry regs uses syms
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨lt, at_⟩ rest => .cons (inv _ _ lt at_).symm (EnvInv.args inv rest)

/-- Writing a defined value keeps the invariant. -/
theorem EnvInv.write {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {env : Nat → Option Nat} {fallback : Nat → Nat → Prop} {regs : RegFile}
    (inv : EnvInv ar E f entry env fallback regs) {d : ssa.ValId} {sy : Nat} {v : FullVal}
    (hv : denote ar E sy = some v) :
    EnvInv ar E f entry (setEnv f env d sy) fallback (regs.write (slot entry d) v) := by
  intro w s lt at_
  by_cases same : w = d
  · subst same
    have here : setEnv f env w sy w.val = some sy := by simp [setEnv, lt]
    unfold SymAt at at_
    rw [here] at at_
    subst at_
    simp [RegFile.write, hv]
  · have keep : setEnv f env d sy w.val = env w.val := by
      unfold setEnv
      split
      · exact Function.update_of_ne (fun h => same (UScalar.eq_of_val_eq h)) _ _
      · rfl
    have at' : SymAt env fallback w.val s := by
      unfold SymAt at at_ ⊢
      rw [keep] at at_
      exact at_
    simp only [RegFile.write]
    rw [if_neg (fun h => same (slot_injective entry h).symm)]
    exact inv w s lt at'

/-- Writing several defined values in order keeps the invariant (a barrier's results, each bound
to its fresh symbol). -/
theorem EnvInv.writeMany {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {fallback : Nat → Nat → Prop} :
    ∀ {env : Nat → Option Nat} {regs : RegFile} (ds : List ssa.ValId) {ss : List Nat}
      {vs : List FullVal},
      EnvInv ar E f entry env fallback regs → ds.length = ss.length →
      List.Forall₂ (fun s v => denote ar E s = some v) ss vs →
      EnvInv ar E f entry ((ds.zip ss).foldl (fun e p => setEnv f e p.1 p.2) env) fallback
        (((ds.map (slot entry)).zip vs).foldl (fun r p => r.write p.1 p.2) regs)
  | _, _, [], [], [], inv, _, .nil => inv
  | _, _, d :: ds, s :: ss, v :: vs, inv, len, .cons hv rest => by
    simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons]
    exact EnvInv.writeMany ds (inv.write hv) (by simpa using len) rest
  | _, _, [], _ :: _, _, _, len, _ => by simp at len
  | _, _, _ :: _, [], _, _, len, _ => by simp at len

/-! ## Rows -/

/-- **A floating row** (one `instrSym` call on a prefix of the arena, of `FloatShape`, defining
one value): pure, it writes its symbol's denotation; fallible, it writes it when its failure
predicate denotes `false` and jumps to its exit block when it denotes `true`. -/
theorem float_row (runtime : Runtime World) (code : Program) (s : State World)
    {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {r : InstrSym}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {E : Env}
    (wf : ar.WF) (bound : ar.length < NONE) (call : SymCall ar f ins args r)
    (shape : FloatShape r) {d : ssa.ValId} {sy : Nat} (hdefs : r.defs = [(d, sy)])
    (hsy : sy ≠ NONE)
    {row : Block} (lowered : instr f base entry ins link = some row)
    (placed : (code.blocks s.currentModule)[s.frame.point.pc]? = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) args)
    (literals : E.literal = link.literal) :
    (r.kind = .pure ∧
        step runtime code s =
          match denote ar E sy with
          | some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v))
          | none => .stuck) ∨
      (r.kind = .fallible ∧ ∃ target, r.exit = some target ∧
        step runtime code s =
          match denoteFails ar E r.fails, denote ar E sy with
          | some false, some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v))
          | some true, _ => jump runtime s (blockPc f base target.val)
          | _, _ => .stuck) := by
  obtain ⟨pre, hpre, hin, hpost, hres⟩ := call
  have wfpre := wf_of_prefix hpre wf
  have boundpre : pre.length < NONE := lt_of_le_of_lt hpre.length_le bound
  have hlen : args.length = (instrOperands ins).length := operands.length_eq.symm
  have sound := instrSym_sound runtime code s wfpre boundpre hin lowered
    (argsDenote_prefix hpre hin operands) literals
  have arena := instrSym_arena (f := f) wfpre hin hlen
  have stepEq : step runtime code s = exec runtime code s row := by
    simp [step, placed]
  rw [stepEq]
  obtain ⟨_, _, defsIn, failsIn⟩ := arena
  generalize hpost' : (instrSym pre f ins args).1 = post at sound defsIn failsIn hpost
  rw [hres] at sound defsIn failsIn
  have sylt : sy < post.length := by
    rcases defsIn (d, sy) (by rw [hdefs]; exact List.mem_singleton_self _) with h | h
    · exact absurd h hsy
    · exact h
  have dsy : denote post E sy = denote ar E sy := (denote_prefix E hpost sy sylt).symm
  rcases shape with ⟨hk', _, _⟩ | ⟨hk', _, hf⟩
  · left
    refine ⟨hk', ?_⟩
    simp only [InstrSound, hdefs, hk'] at sound
    rw [sound, dsy]
    rfl
  · right
    refine ⟨hk', ?_⟩
    simp only [InstrSound, hdefs, hk'] at sound
    obtain ⟨target, hexit, sound⟩ := sound
    refine ⟨target, hexit, ?_⟩
    have flt : r.fails < post.length := by
      rcases failsIn with h | h
      · exact absurd h hf
      · exact h
    have dfl : denoteFails post E r.fails = denoteFails ar E r.fails :=
      (denoteFails_prefix E hpost flt).symm
    rw [sound, dsy, dfl]
    rfl

/-- **A guarded raising row**: a raising row (one definition) whose failure predicate denotes
`false` writes its symbol's denotation. -/
theorem guarded_row (runtime : Runtime World) (code : Program) (s : State World)
    {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {r : InstrSym}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {E : Env}
    (wf : ar.WF) (bound : ar.length < NONE) (call : SymCall ar f ins args r)
    (kind : r.kind = .raising) {d : ssa.ValId} {sy : Nat} (hdefs : r.defs = [(d, sy)])
    (hsy : sy ≠ NONE) (hf : r.fails ≠ NONE) (noFail : denoteFails ar E r.fails = some false)
    {row : Block} (lowered : instr f base entry ins link = some row)
    (placed : (code.blocks s.currentModule)[s.frame.point.pc]? = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) args)
    (literals : E.literal = link.literal) :
    step runtime code s =
      match denote ar E sy with
      | some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v))
      | none => .stuck := by
  obtain ⟨pre, hpre, hin, hpost, hres⟩ := call
  have wfpre := wf_of_prefix hpre wf
  have boundpre : pre.length < NONE := lt_of_le_of_lt hpre.length_le bound
  have hlen : args.length = (instrOperands ins).length := operands.length_eq.symm
  have sound := instrSym_sound runtime code s wfpre boundpre hin lowered
    (argsDenote_prefix hpre hin operands) literals
  have arena := instrSym_arena (f := f) wfpre hin hlen
  have stepEq : step runtime code s = exec runtime code s row := by
    simp [step, placed]
  rw [stepEq]
  obtain ⟨_, _, defsIn, failsIn⟩ := arena
  generalize hpost' : (instrSym pre f ins args).1 = post at sound defsIn failsIn hpost
  rw [hres] at sound defsIn failsIn
  have sylt : sy < post.length := by
    rcases defsIn (d, sy) (by rw [hdefs]; exact List.mem_singleton_self _) with h | h
    · exact absurd h hsy
    · exact h
  have dsy : denote post E sy = denote ar E sy := (denote_prefix E hpost sy sylt).symm
  have flt : r.fails < post.length := by
    rcases failsIn with h | h
    · exact absurd h hf
    · exact h
  have dfl : denoteFails post E r.fails = denoteFails ar E r.fails :=
    (denoteFails_prefix E hpost flt).symm
  simp only [InstrSound, hdefs, kind] at sound
  rw [sound, dsy, dfl, noFail]
  cases denote ar E sy <;> rfl

/-- **A marker** (`Line` / `RedsCheck` / `HeapCheck`) steps to the next row with the registers
unchanged, so the invariant holds after it unchanged; only the process (reduction budget) and the
trace (runtime events) may change. -/
theorem marker_row (runtime : Runtime World) (code : Program) (s : State World)
    {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {r : InstrSym}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {E : Env}
    (wf : ar.WF) (bound : ar.length < NONE) (call : SymCall ar f ins args r)
    (kind : r.kind = .marker)
    {row : Block} (lowered : instr f base entry ins link = some row)
    (placed : (code.blocks s.currentModule)[s.frame.point.pc]? = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) args)
    (literals : E.literal = link.literal) :
    ∃ tr process, step runtime code s = .next tr { s.advance with process } := by
  obtain ⟨pre, hpre, hin, -, hres⟩ := call
  have wfpre := wf_of_prefix hpre wf
  have boundpre : pre.length < NONE := lt_of_le_of_lt hpre.length_le bound
  have sound := instrSym_sound runtime code s wfpre boundpre hin lowered
    (argsDenote_prefix hpre hin operands) literals
  rw [hres] at sound
  have stepEq : step runtime code s = exec runtime code s row := by
    simp [step, placed]
  rw [stepEq]
  simp only [InstrSound, kind] at sound
  obtain ⟨tr, process, h⟩ := sound
  exact ⟨tr, process, h s rfl⟩

theorem denoteAll_forall₂ {ar : Arena} {E : Env} :
    ∀ {syms : List Nat} {vals : List FullVal}, denoteAll ar E syms = some vals →
      List.Forall₂ (fun s v => denote ar E s = some v) syms vals
  | [], vals, h => by
    simp only [denoteAll, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | s :: ss, vals, h => by
    simp only [denoteAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    exact .cons hv (denoteAll_forall₂ (by simpa [denoteAll] using hvs))

/-- **An edge into a block** binds the block's parameters to the edge's argument symbols; with
the arguments denoting `vals`, the invariant holds in the target block (the validator's `bind`). -/
theorem EnvInv.edge {ar : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {env : Nat → Option Nat} {fallback : Nat → Nat → Prop} {regs : RegFile}
    (inv : EnvInv ar E f entry env fallback regs) (params : List ssa.ValId) {args : List Nat}
    {vals : List FullVal} (len : params.length = args.length)
    (denoted : denoteAll ar E args = some vals) :
    EnvInv ar E f entry ((params.zip args).foldl (fun e p => setEnv f e p.1 p.2) env) fallback
      (((params.map (slot entry)).zip vals).foldl (fun r p => r.write p.1 p.2) regs) :=
  EnvInv.writeMany params inv len (denoteAll_forall₂ denoted)

end BeamcProofs.RouteB.Cut
