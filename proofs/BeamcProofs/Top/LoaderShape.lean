/-
`LoaderShape`: the operand shapes the OTP 29.1.2 loader and validator both accept, for the
SCOPE-FRAGMENT groups `F1` frame,
`F2` type tests, `F6` timeout, `S1` test_heap with an allocation list and `S6` put_record.

A group's row closes when two facts are proved and its `GroupLowers` field leaves `InFragment`:
1. `compile_program raw = Ok _` implies `LoaderShape` (the extracted decoder refuses every other
   shape; DECODE row, E1);
2. `LoaderShape` implies the group's `GroupLowers` (`shape_lowers` below, F-A; `S6` has its own
   `PutRecordLoaderShape` and `putRecord_shape_lowers`, F-B).

`S6` refuses a `put_record` creation whose `Id` is not an atom or a literal `{M, N}` pair, as the
reference front end and production's lifter do. OTP's validator rejects it as well
(`beam_validator.erl:1458-1466`) and `erlc` never emits it; only the loader alone would take it
(`docs/OTP29_CONFORMANCE.md`). Out of scope by the lead's ruling, not modelled (`SCOPE-FRAGMENT`
row `putRecord`).

Each clause cites the OTP source that refuses the other shapes: the loader (`beam_load.c`,
`beam_file.c`, `emu/ops.tab`) or the compiler's validator (`beam_validator.erl`). OTP's loader does
not run the validator, so beamc refuses a hand-written `.beam` that the loader would load but the
validator rejects (a type test with fail label 0, `trim` past the frame, `init_yregs` naming a
non-Y register). Under closed-world AOT compilation that is acceptable; `docs/OTP29_CONFORMANCE.md`
records it. That `LoaderShape` agrees with OTP is part of `TCB-REFSEM`; SF's module-level
differential covers it with modules OTP refuses.

Operand resolution (a label operand names a label of the module, a source operand is a register
below 1024 or an immediate that resolves, an atom operand indexes the atom table) is stated with
the reference front end's own resolvers, so clause 1 and clause 2 meet on the same terms.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.Fragment

namespace BeamcProofs.Top.Loader

open Aeneas.Std BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open beamc_core.beam (BeamArg BeamInstr BeamModule)
open private pairs lowerSingle lowerStructured from BeamcProofs.Frontend.DecodeInstructions

/-- A branch operand: a nonzero label of the module. Type tests branch to a real label;
`beam_validator:type_test/4` rejects label 0 (`beam_validator.erl:1917-1921`). -/
def LabelOk (ctx : Frontend.Context) (arg : BeamArg) : Prop :=
  (ctx.jumpTarget arg).isSome

/-- A source operand: a register below 1024 or an immediate that resolves. -/
def SrcOk (ctx : Frontend.Context) (arg : BeamArg) : Prop :=
  (ctx.src arg).isSome

/-- A register operand. The native-record tests load only with one (`emu/ops.tab:1631-1664`). -/
def RegOk (arg : BeamArg) : Prop :=
  (Frontend.register arg).isSome

/-- An atom operand naming an entry of the atom table. -/
def AtomOk (ctx : Frontend.Context) (arg : BeamArg) : Prop :=
  (ctx.atom arg).isSome

/-- The scope of `is_record_accessible` is an atom of the module's atom table. -/
def ScopeOk (m : BeamModule) : BeamArg → Prop
  | .Atom a => a.val < m.atoms.val.length
  | _ => False

/-- `F1` frame (`frameOps` = 13, 136, 172).
- `allocate_heap` 13 `StackNeed HeapNeed Live` (`genop.tab:98-103`): two `u` operands around a
  heap need that is a `u` or an allocation list the loader accepts: at most 3 entries, kinds 0-2,
  a sum of at most `INT32_MAX` words (`beam_file.c:2233-2277`, `marshal_allocation_list`).
- `trim` 136 `N Remaining` (`genop.tab:493-496`): two `u`; the frame `N + Remaining` fits the
  Y window (`beam_validator.erl:620-626`; Y registers are below 1024, `Frontend.register`).
- `init_yregs` 172 `ListOfYRegs` (`genop.tab:626-628`): a list of Y registers below 1024
  (`beam_validator.erl:429-437`). -/
def frameShape (ins : BeamInstr) : Prop :=
  match ins.opcode.val, ins.args.val with
  | 13, [.Unsigned _, heap, .Unsigned _] => (Frontend.heapNeed heap).isSome
  | 136, [.Unsigned count, .Unsigned remaining] => count.val + remaining.val ≤ 1024
  | 172, [.List regs] => ∀ r ∈ regs.val, (Frontend.yRegister r).isSome
  | _, _ => False

/-- `F2` type tests (`typeTestOps`). Every one takes a fail label first (`genop.tab`).
- One-operand tests 45, 46, 47, 49, 50, 51, 53, 55, 77, 114, 129: `Fail Src`.
- `is_function2` 115 `Fail Src Arity`; the arity is any source (`instrs.tab:963-967`).
- `is_tagged_tuple` 159 `Fail Src Arity Atom`: `u` arity, nonzero, since the emulator reads
  element 1 after the arity word (`instrs.tab:1023-1030`), and an atom tag.
- `is_any_native_record` 186 `Fail Src`, `is_native_record` 187 `Fail Src Module Name`,
  `is_record_accessible` 190 `Fail Src Scope`: a register operand (`emu/ops.tab:1631-1664`);
  187 names two atoms, 190 an atom scope (`ops.tab:1661-1664`). -/
def typeTestShape (ctx : Frontend.Context) (ins : BeamInstr) : Prop :=
  match ins.opcode.val, ins.args.val with
  | 45, [fail, src] | 46, [fail, src] | 47, [fail, src] | 49, [fail, src]
  | 50, [fail, src] | 51, [fail, src] | 53, [fail, src] | 55, [fail, src]
  | 77, [fail, src] | 114, [fail, src] | 129, [fail, src] =>
    LabelOk ctx fail ∧ SrcOk ctx src
  | 115, [fail, src, arity] => LabelOk ctx fail ∧ SrcOk ctx src ∧ SrcOk ctx arity
  | 159, [fail, src, .Unsigned arity, tag] =>
    LabelOk ctx fail ∧ SrcOk ctx src ∧ arity.val ≠ 0 ∧ AtomOk ctx tag
  | 186, [fail, src] => LabelOk ctx fail ∧ RegOk src
  | 187, [fail, src, modArg, nameArg] =>
    LabelOk ctx fail ∧ RegOk src ∧ AtomOk ctx modArg ∧ AtomOk ctx nameArg
  | 190, [fail, src, scope] => LabelOk ctx fail ∧ RegOk src ∧ ScopeOk ctx.module scope
  | _, _ => False

/-- `F6` `timeout` 22 takes no operand (`genop.tab`, `emu/msg_instrs.tab:274-283`). -/
def timeoutShape (ins : BeamInstr) : Prop :=
  ins.opcode.val = 22 ∧ ins.args.val = []

/-- `S1` `test_heap` 16 `HeapNeed Live`: a heap need as for `allocate_heap` and a `u`. -/
def testHeapShape (ins : BeamInstr) : Prop :=
  match ins.opcode.val, ins.args.val with
  | 16, [heap, .Unsigned _] => (Frontend.heapNeed heap).isSome
  | _, _ => False

/-- `S6` `put_record` 189 `Fail Id Src Dst Live Updates` (`genop.tab:736-740`). The loader
(`emu/ops.tab:1641-1647`) takes three forms; the reference resolves each with its own resolvers:
- local creation, `Src` nil and `Id` an atom: `create_local_record` (`generators.tab:255-297`)
  forces a load error when the module declares no record of that name, and
  `beam_validator:put_record_type/4` (`beam_validator.erl:1437-1446`) rejects the name `'_'`, so
  `Id` names a declared record whose layout resolves (`Context.recordLayout`);
- creation with any other `Id` (`i_create_native_record`): erlc emits only the literal `{M, N}`;
  the loader and the validator accept any `Id`, and the reference refuses one that is not a
  literal pair of atoms (a refusal OTP does not make, recorded in the S6 census row);
- update, `Src` an X or Y register (`i_update_native_record`).
`Fail` is a label or 0, `Dst` a register, and `Updates` an even list of atom keys and source
operands (`beam_validator:verify_put_record/7`, `beam_validator.erl:1415-1435`).

Three points are the author's reading, not cited line by line:
- "a declared record" is taken to be "`Context.recordLayout` resolves" (the record is in `Recs`
  and its field atoms and defaults resolve);
- the keys of `Updates` are atoms (the validator asks only for literals, `verify_keys only_literals`);
- the validator rejects an empty `Updates` for an update (`forbid_empty`); `putRecordShape` does not
  ask for it, which is weaker and does not affect soundness. -/
def putRecordShape (ctx : Frontend.Context) (ins : BeamInstr) : Prop :=
  match ins.opcode.val, ins.args.val with
  | 189, [fail, id, record, dst, .Unsigned _, .List fields] =>
    (ctx.failTarget fail).isSome ∧ RegOk dst ∧
    (∃ ps, pairs fields.val = some ps ∧
      ∀ p ∈ ps, AtomOk ctx p.1 ∧ SrcOk ctx p.2) ∧
    (match record with
     | .Nil =>
       match id with
       | .LiteralRef i => ∃ m n, ctx.literals[i.val]?.join = some (.tuple [.atom m, .atom n])
       | _ => (ctx.recordLayout id).isSome
     | _ => RegOk record)
  | _, _ => False

/-- Every instruction of the four groups has a shape the OTP 29.1.2 loader and validator accept. Like `GroupLowers`, it
ranges over all of `m.code`, reachable or not. -/
def LoaderShape (link : Frontend.Linkage) (m : BeamModule)
    (literals : List (Option FullVal)) : Prop :=
  ∀ ctx, Frontend.moduleContext link m literals = some ctx →
    ∀ (index : Nat) (ins : BeamInstr), m.code.val[index]? = some ins →
      (ins.opcode.val ∈ Fragment.frameOps → frameShape ins) ∧
      (ins.opcode.val ∈ Fragment.typeTestOps → typeTestShape ctx ins) ∧
      (ins.opcode.val ∈ Fragment.timeoutOps → timeoutShape ins) ∧
      (ins.opcode.val ∈ Fragment.testHeapOps → testHeapShape ins)

/-- `S6`: every `put_record` of the module has a shape the OTP 29.1.2 loader and validator accept.
It is kept apart from `LoaderShape`, whose clause 1 (`Top/LoaderShapeDecode.lean`) rests on the
extracted decoder's per-instruction checks: `beam::validate::check_loader_shape` does not check
`put_record`, so clause 1 for `S6` is still open. Like `GroupLowers`, it ranges over all of
`m.code`, reachable or not. -/
def PutRecordLoaderShape (link : Frontend.Linkage) (m : BeamModule)
    (literals : List (Option FullVal)) : Prop :=
  ∀ ctx, Frontend.moduleContext link m literals = some ctx →
    ∀ (index : Nat) (ins : BeamInstr), m.code.val[index]? = some ins →
      ins.opcode.val ∈ Fragment.putRecordOps → putRecordShape ctx ins

/-! ### `LoaderShape` implies `GroupLowers` (clause 2) -/

section Lowers

variable {ctx : Frontend.Context} {pc : Nat} {ins : BeamInstr}

theorem lowerSource_of_lowerInstruction (h : (Frontend.lowerInstruction ctx pc ins).isSome) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  obtain ⟨row, e⟩ := Option.isSome_iff_exists.mp h
  unfold LiftGuard.lowerSource
  simp [e]

theorem lowerSource_of_trim (h : (LiftGuard.decodeTrim ins).isSome) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  unfold LiftGuard.lowerSource
  repeat' split
  all_goals simp_all [Option.isSome_map]

private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome) → (xs.mapM f).isSome
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (xs := xs) fun z hz => h z (by simp [hz]))
    simp [List.mapM_cons, hy, hys]

private theorem src_of_reg {arg : BeamArg} (h : RegOk arg) : SrcOk ctx arg := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  simp [SrcOk, Frontend.Context.src, Frontend.source, hr]

/-- The reference row of a type test with source operands `srcs`. -/
private theorem test_lowers {fail : BeamArg} {srcs : List BeamArg} (test : TypeTest)
    (e : Frontend.lowerInstruction ctx pc ins = Option.map (· :: [])
      (do let vs ← srcs.mapM ctx.src; let t ← ctx.jumpTarget fail; return FullBeam.Instr.exec (.typeTest test) vs [] (some t)))
    (hf : LabelOk ctx fail) (hs : ∀ x ∈ srcs, SrcOk ctx x) :
    (Frontend.lowerInstruction ctx pc ins).isSome := by
  obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.mp (mapM_isSome hs)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hf
  rw [e]
  simp [hv, ht]

private theorem reg_some {src : BeamArg} (hr : RegOk src) :
    ∃ s, ((Frontend.register src).map fun _ => src) = some src ∧ ctx.src src = some s := by
  obtain ⟨r, hrr⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (src_of_reg (ctx := ctx) hr)
  exact ⟨s, by simp [hrr], hs⟩

theorem typeTest_lowers (h : typeTestShape ctx ins) (mem : ins.opcode.val ∈ Fragment.typeTestOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  unfold typeTestShape at h
  simp only [Fragment.typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at h mem ⊢
  generalize hargs : args.val = a at h
  rcases mem with op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op <;>
    rw [op] at h <;> split at h <;> try contradiction
  case h_1 => exact test_lowers .integer (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_2 => exact test_lowers .float (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_3 => exact test_lowers .number (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_4 => exact test_lowers .pid (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_5 => exact test_lowers .reference (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_6 => exact test_lowers .port (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_7 => exact test_lowers .binary (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_8 => exact test_lowers .list (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_9 => exact test_lowers .function (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_10 => exact test_lowers .boolean (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_11 => exact test_lowers .bitstring (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1 (by simpa using h.2)
  case h_12 =>
    exact test_lowers .functionArity (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h.1
      (by simpa using h.2)
  case h_13 _ _ fail src arity tag _ =>
    obtain ⟨hf, hs, hn, ha⟩ := h
    obtain ⟨tg, htg⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨k, rfl⟩ : ∃ k, tag = .Atom k := by
      cases tag <;> simp_all [Frontend.Context.atom]
    have e : Frontend.lowerInstruction ctx pc { opcode := opcode, args := args } =
        Option.map (· :: []) (if arity.val = 0 then none else
          (do let tg ← ctx.atom (.Atom k); let vs ← [src].mapM ctx.src; let t ← ctx.jumpTarget fail; return FullBeam.Instr.exec (.typeTest (.taggedTuple arity.val tg)) vs [] (some t))) := by
      simp only [Frontend.lowerInstruction, op, hargs]; rfl
    rw [e]
    simp [hn, htg, hsv, ht, List.mapM_cons]
  case h_14 _ _ fail src _ =>
    obtain ⟨s, hreg, hs⟩ := reg_some (ctx := ctx) h.2
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
    have e : Frontend.lowerInstruction ctx pc { opcode := opcode, args := args } =
        Option.map (· :: [])
          (do let a ← (Frontend.register src).map (fun _ => src); let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget fail; return FullBeam.Instr.exec (.typeTest .anyNativeRecord) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, hargs]; rfl
    rw [e]
    simp [hreg, hs, ht, List.mapM_cons]
  case h_15 _ _ fail src modArg nameArg _ =>
    obtain ⟨hf, hr, hm, hn⟩ := h
    obtain ⟨s, hreg, hs⟩ := reg_some (ctx := ctx) hr
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨mv, hmv⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨mk, rfl⟩ : ∃ k, modArg = .Atom k := by
      cases modArg <;> simp_all [Frontend.Context.atom]
    obtain ⟨nk, rfl⟩ : ∃ k, nameArg = .Atom k := by
      cases nameArg <;> simp_all [Frontend.Context.atom]
    have e : Frontend.lowerInstruction ctx pc { opcode := opcode, args := args } =
        Option.map (· :: [])
          (do let m ← ctx.atom (.Atom mk); let n ← ctx.atom (.Atom nk); let a ← (Frontend.register src).map (fun _ => src); let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget fail; return FullBeam.Instr.exec (.typeTest (.nativeRecord m n)) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, hargs]; rfl
    rw [e]
    simp [hmv, hnv, hreg, hs, ht, List.mapM_cons]
  case h_16 _ _ fail src scope _ =>
    obtain ⟨hf, hr, hsc⟩ := h
    obtain ⟨s, hreg, hs⟩ := reg_some (ctx := ctx) hr
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨k, rfl⟩ : ∃ k, scope = .Atom k := by
      cases scope <;> simp_all [ScopeOk]
    have hname : ∃ nm, ctx.module.atoms.val[k.val]? = some nm := by
      simp only [ScopeOk] at hsc
      exact ⟨_, List.getElem?_eq_getElem hsc⟩
    obtain ⟨nm, hname⟩ := hname
    have e : Frontend.lowerInstruction ctx pc { opcode := opcode, args := args } =
        Option.map (· :: [])
          (do let scopeName ← ctx.module.atoms.val[k.val]?; let a ← (Frontend.register src).map (fun _ => src); let vs ← [a].mapM ctx.src; let t ← ctx.jumpTarget fail; return FullBeam.Instr.exec (.typeTest (.recordAccessible (if scopeName = "external" then none else some ctx.modAtom))) vs [] (some t)) := by
      simp only [Frontend.lowerInstruction, op, hargs]; rfl
    rw [e]
    simp [hname, hreg, hs, ht, List.mapM_cons]

private theorem gc_lowers {heap : BeamArg}
    (e : Frontend.lowerInstruction ctx pc ins =
      Option.map (· :: []) (do let w ← Frontend.heapNeed heap; return FullBeam.Instr.exec (.gcSafepoint w) [] []))
    (hw : (Frontend.heapNeed heap).isSome) :
    (Frontend.lowerInstruction ctx pc ins).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
  rw [e]
  simp [hw]

private theorem nil_lowers {regs : List BeamArg}
    (e : Frontend.lowerInstruction ctx pc ins =
      Option.map (· :: []) (do let dsts ← regs.mapM Frontend.yRegister; return FullBeam.Instr.exec (.nilFill dsts.length) [] dsts))
    (h : ∀ r ∈ regs, (Frontend.yRegister r).isSome) :
    (Frontend.lowerInstruction ctx pc ins).isSome := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (mapM_isSome h)
  rw [e]
  simp [hds]

theorem frame_lowers (h : frameShape ins) (mem : ins.opcode.val ∈ Fragment.frameOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  unfold frameShape at h
  simp only [Fragment.frameOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at h mem ⊢
  generalize hargs : args.val = a at h
  rcases mem with op | op | op <;>
    rw [op] at h <;> split at h <;> try contradiction
  case h_1 =>
    exact lowerSource_of_lowerInstruction
      (gc_lowers (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h)
  case h_2 => exact lowerSource_of_trim (by simp [LiftGuard.decodeTrim, op, hargs, h])
  case h_3 =>
    exact lowerSource_of_lowerInstruction
      (nil_lowers (by simp only [Frontend.lowerInstruction, op, hargs]; rfl) h)

theorem timeout_lowers (h : timeoutShape ins) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  rcases ins with ⟨opcode, args⟩
  obtain ⟨hop, hargs⟩ := h
  simp only at hop hargs
  have e : Frontend.lowerInstruction ctx pc { opcode := opcode, args := args } =
      Option.map (· :: []) (some (FullBeam.Instr.exec .recvTimeout [] [])) := by
    simp only [Frontend.lowerInstruction, hop, hargs]; rfl
  rw [e]
  rfl

theorem testHeap_lowers (h : testHeapShape ins) (mem : ins.opcode.val ∈ Fragment.testHeapOps) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  unfold testHeapShape at h
  simp only [Fragment.testHeapOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases ins with ⟨opcode, args⟩
  simp only at h mem ⊢
  generalize hargs : args.val = a at h
  rw [mem] at h
  split at h <;> try contradiction
  exact lowerSource_of_lowerInstruction
    (gc_lowers (by simp only [Frontend.lowerInstruction, mem, hargs]; rfl) h)

private theorem orElse_right {α : Type} {x y : Option α} (h : y.isSome) : (x <|> y).isSome := by
  cases x with
  | some _ => rfl
  | none => exact h

private theorem orElse_left {α : Type} {x y : Option α} (h : x.isSome) : (x <|> y).isSome := by
  cases x with
  | some _ => rfl
  | none => cases h

theorem putRecord_lowers (h : putRecordShape ctx ins) :
    (LiftGuard.lowerSource ctx pc ins).isSome := by
  apply lowerSource_of_lowerInstruction
  rcases ins with ⟨opcode, args⟩
  unfold putRecordShape at h
  generalize hop : opcode.val = o at h
  generalize hargs : args.val = a at h
  split at h
  · rename_i fail id record dst live fields
    obtain ⟨hfail, hdst, ⟨ps, hps, hpairs⟩, hrec⟩ := h
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (f := ctx.atom ∘ Prod.fst) fun p mem => (hpairs p mem).1)
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome (f := ctx.src ∘ Prod.snd) fun p mem => (hpairs p mem).2)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdst
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hfail
    have structured :
        (lowerStructured ctx 189 [fail, id, record, dst, .Unsigned live, .List fields]).isSome := by
      unfold lowerStructured
      simp only [hps, hks, hvs, hd, hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      split at hrec
      · split at hrec
        · obtain ⟨m, n, hlit⟩ := hrec
          simp [hlit]
        · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hrec
          rename_i notLiteral
          cases id
          case LiteralRef i => exact (notLiteral i rfl).elim
          all_goals simp_all
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrec
        rename_i notNil
        cases record <;> simp_all
    have single : (lowerSingle ctx pc 189 [fail, id, record, dst, .Unsigned live, .List fields]).isSome := by
      unfold lowerSingle
      exact orElse_right (orElse_right (orElse_left structured))
    simp only [Frontend.lowerInstruction, hop, hargs]
    simpa using single
  · exact h.elim

end Lowers

/-- Clause 2: a module whose instructions have the shapes OTP accepts satisfies the four
`GroupLowers` fields `frame`, `typeTests`, `timeout` and `testHeap` of `InFragment`. -/
theorem shape_lowers {link : Frontend.Linkage} {m : BeamModule}
    {literals : List (Option FullVal)} (h : LoaderShape link m literals) :
    Fragment.GroupLowers link m literals Fragment.frameOps ∧
    Fragment.GroupLowers link m literals Fragment.typeTestOps ∧
    Fragment.GroupLowers link m literals Fragment.timeoutOps ∧
    Fragment.GroupLowers link m literals Fragment.testHeapOps := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro ctx hctx index ins hins mem pc _
  · exact frame_lowers ((h ctx hctx index ins hins).1 mem) mem
  · exact typeTest_lowers ((h ctx hctx index ins hins).2.1 mem) mem
  · exact timeout_lowers ((h ctx hctx index ins hins).2.2.1 mem)
  · exact testHeap_lowers ((h ctx hctx index ins hins).2.2.2 mem) mem

/-- Clause 2 for `S6`: a module whose `put_record`s have the shapes OTP accepts satisfies the
`GroupLowers` field `putRecord` of `InFragment`. -/
theorem putRecord_shape_lowers {link : Frontend.Linkage} {m : BeamModule}
    {literals : List (Option FullVal)} (h : PutRecordLoaderShape link m literals) :
    Fragment.GroupLowers link m literals Fragment.putRecordOps := by
  intro ctx hctx index ins hins mem pc _
  exact putRecord_lowers (h ctx hctx index ins hins mem)

end BeamcProofs.Top.Loader
