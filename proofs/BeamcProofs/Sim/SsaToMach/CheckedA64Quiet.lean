import BeamcProofs.Sim.SsaToMach.CheckedQuietLayout
import BeamcProofs.Sim.MachToIsa.A64RecordedLayout

set_option maxHeartbeats 350000

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std Result beamc_core
open BeamcProofs.A64
open BeamcProofs.Spec
open encode.aarch64 (A64Emitter OpsState)

private theorem fetch_at_word {code : List U8} {words : List (BitVec 32)} {pc : Nat}
    (image : CodeAt code pc words) (i : Nat) (w : BitVec 32) (word : words[i]? = some w) :
    fetch32 code (pc + 4 * i) = some w := by
  induction words generalizing pc i with
  | nil => simp at word
  | cons head tail ih =>
    cases i with
    | zero =>
      have same : head = w := by simpa using word
      subst w
      simpa using codeAt_head image
    | succ i =>
      have position : pc + 4 * (i + 1) = pc + 4 + 4 * i := by omega
      rw [position]
      exact ih (codeAt_tail image) i (by simpa using word)

private theorem selected_word {code : List U8} {s t : A64St} {w : BitVec 32} {inst : Inst}
    (step : A64Ordinary code s t) (fetched : fetch32 code s.pc = some w)
    (decoded : decodeA64 w = some inst) : ExecA64 s inst t := by
  obtain ⟨_, _, hf, hd, _, exec⟩ := step
  rw [fetched] at hf
  cases Option.some.inj hf
  rw [decoded] at hd
  exact Option.some.inj hd ▸ exec

private theorem emit_compare {ops : Slice mach.MachOp} {i : Usize}
    {e out : A64Emitter} {st : OpsState}
    (row : ops.val[i.val]? = some (.CmpRI 1#u8 0#i32))
    (emitted : encode.aarch64.A64Emitter.cmp_ri e 1#u8 0#i32 = ok out) :
    encode.aarch64.emit_op e st ops i 0#u32 = ok (1#usize, out, st) := by
  simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ row, bind_ok, emitted]

private theorem emit_value {ops : Slice mach.MachOp} {i : Usize} {value : U64}
    {e out : A64Emitter} {st : OpsState}
    (row : ops.val[i.val]? = some (.MovRI 0#u8 value))
    (emitted : encode.aarch64.A64Emitter.mov_imm e 0#u8 value = ok out) :
    encode.aarch64.emit_op e st ops i 0#u32 = ok (1#usize, out, st) := by
  simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ row, bind_ok, emitted]

private theorem compare_pc {s t : A64St} {rn : BitVec 5} {imm : BitVec 12}
    (executed : ExecA64 s (.addSubImm true true false 31 rn imm) t) : t.pc = s.pc + 4 := by
  cases executed
  rfl

private theorem cmp_span {ops : Slice mach.MachOp} {start finish : A64Emitter × OpsState}
    (h : A64History ops.val ops.val.length start finish) (plan : A64Plan h)
    {code} (patched : A64Patched plan.fixups finish.2.fix_pos.val.length code)
    {i : Usize} (row : ops.val[i.val]? = some (.CmpRI 1#u8 0#i32))
    (room : (h.atOp i.val).1.buf.val.length + 4 ≤ U32.max)
    (run : encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)) :
    h.addr (i.val + 1) = h.addr i.val + 4 ∧
      ∀ s t : A64St, s.pc = h.addr i.val → A64Ordinary code s t → t.pc = h.addr (i.val + 1) := by
  obtain ⟨out, w, step, image, decoded⟩ :=
    cmp_ri_spec (h.atOp i.val).1 1#u8 0#i32 (by decide) (by decide) room
  have selected := emit_compare (ops := ops) (i := i) (e := (h.atOp i.val).1)
    (out := out) (st := (h.atOp i.val).2) row step
  have state :
      (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2) =
        (1#usize, out, (h.atOp i.val).2) := Result.ok_injective (run.symm.trans selected)
  have same : (h.atOp (i.val + 1)).1.buf.val = out.buf.val :=
    congrArg (fun state : Usize × A64Emitter × OpsState => state.2.1.buf.val) state
  have bytes : (h.atOp (i.val + 1)).1.buf.val =
      (h.atOp i.val).1.buf.val ++ ([w].map le32).flatten := same.trans image
  obtain ⟨fetched, next⟩ := A64Recorded.straight_bytes h plan patched (i := i.val)
    (op := mach.MachOp.CmpRI 1#u8 0#i32) row trivial (ws := [w]) bytes
  have width : h.addr (i.val + 1) = h.addr i.val + 4 := next
  refine ⟨width, ?_⟩
  intro s t pc ordinary
  have here : fetch32 code s.pc = some w := by rw [pc]; exact codeAt_head fetched
  exact (compare_pc (selected_word ordinary here decoded)).trans
    ((congrArg (· + 4) pc).trans width.symm)

private theorem write_zero_pc (s : A64St) (r : Reg) (v : BitVec 64) :
    (s.wz r v).pc = s.pc := by
  unfold A64St.wz
  split <;> rfl

private theorem write_stack_pc (s : A64St) (r : Reg) (v : BitVec 64) :
    (s.wsp r v).pc = s.pc := by
  unfold A64St.wsp
  split <;> rfl

private theorem movrun_linear {x y : BitVec 64} {insts : List Inst} (run : MovRun x insts y)
    {inst : Inst} (member : inst ∈ insts) {s t} (exec : ExecA64 s inst t) :
    t.pc = s.pc + 4 := by
  induction insts generalizing x with
  | nil => cases member
  | cons op rest ih =>
    obtain ⟨_, effect, steps⟩ := run
    rcases List.mem_cons.mp member with rfl | inTail
    · cases inst <;> simp only [MovStep] at effect
      case movWide => cases exec; simp [A64St.adv, write_zero_pc]
      case logicImm =>
        cases exec
        split <;> simp [A64St.adv, A64St.setF, write_zero_pc, write_stack_pc]
    · exact ih steps inTail

private theorem move_span {ops : Slice mach.MachOp} {start finish : A64Emitter × OpsState}
    (h : A64History ops.val ops.val.length start finish) (plan : A64Plan h)
    {code} (patched : A64Patched plan.fixups finish.2.fix_pos.val.length code)
    {i : Usize} {value : U64} (row : ops.val[i.val]? = some (.MovRI 0#u8 value))
    (room : (h.atOp i.val).1.buf.val.length + 16 ≤ U32.max)
    (run : encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)) :
    ∃ words ≤ 4, h.addr (i.val + 1) = h.addr i.val + 4 * words ∧
      ∀ k < words, ∀ s t : A64St, s.pc = h.addr i.val + 4 * k →
        A64Ordinary code s t → t.pc = s.pc + 4 := by
  obtain ⟨out, words, insts, step, image, length, decoded, _, executes⟩ :=
    mov_imm_spec (h.atOp i.val).1 0#u8 value room
  have selected := emit_value (ops := ops) (i := i) (e := (h.atOp i.val).1)
    (out := out) (st := (h.atOp i.val).2) row step
  have state :
      (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2) =
        (1#usize, out, (h.atOp i.val).2) := Result.ok_injective (run.symm.trans selected)
  have same : (h.atOp (i.val + 1)).1.buf.val = out.buf.val :=
    congrArg (fun state : Usize × A64Emitter × OpsState => state.2.1.buf.val) state
  obtain ⟨fetched, next⟩ := A64Recorded.straight_bytes h plan patched (i := i.val) (op := mach.MachOp.MovRI 0#u8 value)
    row trivial (ws := words) (same.trans image)
  refine ⟨words.length, length, next, ?_⟩
  intro k within s t pc ordinary
  have len : words.length = insts.length := by simpa using congrArg List.length decoded
  let w := words[k]
  let op := insts[k]'(by omega)
  have atWord := fetch_at_word fetched k w (List.getElem?_eq_getElem within)
  have atInst : decodeA64 w = some op := by
    have sameAt := congrArg (fun xs : List (Option Inst) => xs[k]?) decoded
    simpa [List.getElem?_map, List.getElem?_eq_getElem within, List.getElem?_eq_getElem (show k < insts.length by omega), w, op]
      using sameAt
  have here : fetch32 code s.pc = some w := by rw [pc]; exact atWord
  have executed := selected_word ordinary here atInst
  apply movrun_linear (executes 0).1 _ executed
  exact List.getElem_mem (by omega)

private theorem load_pc {s t : A64St} {rt rn : Reg} {off : BitVec 12}
    (executed : ExecA64 s (.ldStImm true false rt rn off) t) : t.pc = s.pc + 4 := by
  cases executed
  simp [A64St.transfer64, A64St.adv, write_zero_pc]

private theorem emit_load {ops : Slice mach.MachOp} {i : Usize}
    {e out : A64Emitter} {st : OpsState}
    (row : ops.val[i.val]? = some (.Load 1#u8 31#u8 saveOffset))
    (emitted : encode.aarch64.A64Emitter.load e 1#u8 31#u8 saveOffset = ok out) :
    encode.aarch64.emit_op e st ops i 0#u32 = ok (1#usize, out, st) := by
  simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ row, bind_ok, emitted]

private theorem load_span {ops : Slice mach.MachOp} {start finish : A64Emitter × OpsState}
    (h : A64History ops.val ops.val.length start finish) (plan : A64Plan h)
    {code} (patched : A64Patched plan.fixups finish.2.fix_pos.val.length code)
    {i : Usize} (row : ops.val[i.val]? = some (.Load 1#u8 31#u8 saveOffset))
    (room : (h.atOp i.val).1.buf.val.length + 4 ≤ U32.max)
    (run : encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)) :
    h.addr i.val < h.addr (i.val + 1) ∧
      ∀ s t : A64St, s.pc = h.addr i.val → A64Ordinary code s t → t.pc = h.addr (i.val + 1) := by
  obtain ⟨out, w, step, image, decoded⟩ :=
    load_scaled_spec (h.atOp i.val).1 1#u8 31#u8 saveOffset (by decide) (by unfold ScaledOff; decide) room
  have selected := emit_load (ops := ops) (i := i) (e := (h.atOp i.val).1)
    (out := out) (st := (h.atOp i.val).2) row step
  have state :
      (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2) =
        (1#usize, out, (h.atOp i.val).2) := Result.ok_injective (run.symm.trans selected)
  have same : (h.atOp (i.val + 1)).1.buf.val = out.buf.val :=
    congrArg (fun state : Usize × A64Emitter × OpsState => state.2.1.buf.val) state
  obtain ⟨fetched, next⟩ := A64Recorded.straight_bytes h plan patched (i := i.val)
    (op := mach.MachOp.Load 1#u8 31#u8 saveOffset) row trivial (ws := [w]) (same.trans image)
  have width : h.addr (i.val + 1) = h.addr i.val + 4 := next
  refine ⟨by omega, ?_⟩
  intro s t pc ordinary
  have here : fetch32 code s.pc = some w := by rw [pc]; exact codeAt_head fetched
  exact (load_pc (selected_word ordinary here decoded)).trans
    ((congrArg (· + 4) pc).trans width.symm)

private theorem jump_pc {ops code address pending i label dest}
    (layout : A64Layout ops code address pending) (row : ops[i]? = some (.Jmp label))
    (target : LabelAt ops label dest) {s t : A64St}
    (atBranch : s.pc = address i) (stepped : A64Ordinary code s t) :
    t.pc = address dest := by
  obtain ⟨_, _, _, atBytes, decoded, lands⟩ := layout.jmp _ _ row
  have here := atBytes
  rw [← atBranch] at here
  have executed := selected_word stepped here decoded
  cases executed with
  | branch actual =>
    rw [atBranch, lands _ target] at actual
    exact Option.some.inj actual.symm

private theorem branch_pc {ops code address pending i cc label dest}
    (layout : A64Layout ops code address pending) (row : ops[i]? = some (.Jcc cc label))
    (target : LabelAt ops label dest) {s t : A64St}
    (atBranch : s.pc = address i) (stepped : A64Ordinary code s t) :
    t.pc = address (i + 1) ∨ t.pc = address dest := by
  obtain ⟨_, _, _, _, atBytes, decoded, next, lands⟩ := layout.jcc _ _ _ row
  have here := atBytes
  rw [← atBranch] at here
  have executed := selected_word stepped here decoded
  cases executed with
  | bcondNot =>
    exact Or.inl ((congrArg (· + 4) atBranch).trans next.symm)
  | bcondTaken _ actual =>
    rw [atBranch, lands _ target] at actual
    exact Or.inr (Option.some.inj actual.symm)

private theorem debit_fallthrough (site : Site p runtime entry) {code address pending}
    (first : pending 0 = none)
    (layout : A64Layout (site.ops 27#u8).val code address pending) {s t : A64St} {cost}
    (entryPC : s.pc = address 0) (check : A64Reduction code s cost false t) :
    t.pc = address 3 := by
  obtain ⟨_, _, next, _, spec⟩ :=
    layout.straight 0 (.AluRI .Sub 27#u8 site.debit) rfl trivial
  have debitVal := ReductionPlacement.debitImmediate_val site.cost.val
  change site.debit.val = _ at debitVal
  have range := ReductionPlacement.emittedCost_positive site.positive
  obtain ⟨_, rfl, _⟩ := spec first site.debit rfl (by omega) (by omega)
  change address 1 = address 0 + 4 at next
  obtain ⟨_, _, _, _, _, _, branchWidth, _⟩ := layout.jcc 1 .Le 1#u32 rfl
  change address 2 = address 1 + 4 at branchWidth
  have hot := layout.label 2 0#u32 rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, falls, executed⟩ := check
  cases executed with
  | bcondTaken yes _ => rw [yes] at falls; cases falls
  | bcondNot _ =>
    change s.pc + 4 + 4 = address 3
    have eq : address 3 = address 2 := hot.2.2
    omega

private def arm (start stop pc : Nat) : Prop :=
  ∃ k, pc = start + 4 * k ∧ pc ≤ stop

private def hotA64 (a : Nat → Nat) (pc : Nat) : Prop :=
  pc = a 0 ∨ pc = a 3 ∨ pc = a 4 ∨ pc = a 5 ∨
    arm (a 11) (a 12) pc ∨ arm (a 14) (a 15) pc ∨ pc = a 16 ∨ pc = a 8 ∨ pc = a 9

private def rankA64 (a : Nat → Nat) (pc : Nat) : Nat :=
  if pc < a 3 then 10
  else if pc ≤ a 3 then 8
  else if pc = a 8 then 10
  else if pc = a 9 then 9
  else if pc ≤ a 4 then 7
  else if pc ≤ a 5 then 6
  else if a 11 ≤ pc ∧ pc ≤ a 12 then 1 + (a 12 - pc) / 4
  else if a 14 ≤ pc ∧ pc ≤ a 15 then 1 + (a 15 - pc) / 4
  else 0

private theorem rank_facts (a : Nat → Nat) (beforeHot : a 0 < a 3)
    (order : a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 11 ∧ a 12 < a 14 ∧ a 15 < a 16)
    (coldOrder : a 5 < a 8 ∧ a 8 < a 9 ∧ a 9 < a 11)
    (yesOrder : a 11 ≤ a 12) (noOrder : a 14 ≤ a 15) :
    rankA64 a (a 0) = 10 ∧ rankA64 a (a 3) = 8 ∧ rankA64 a (a 4) = 7 ∧ rankA64 a (a 5) = 6 ∧
    rankA64 a (a 8) = 10 ∧ rankA64 a (a 9) = 9 ∧
    (∀ pc, a 11 ≤ pc → pc ≤ a 12 → rankA64 a pc = 1 + (a 12 - pc) / 4) ∧
    (∀ pc, a 14 ≤ pc → pc ≤ a 15 → rankA64 a pc = 1 + (a 15 - pc) / 4) ∧
    rankA64 a (a 16) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rankA64, beforeHot]
  · simp [rankA64]
  · unfold rankA64; split_ifs <;> omega
  · unfold rankA64; split_ifs <;> omega
  · unfold rankA64; split_ifs <;> omega
  · unfold rankA64; split_ifs <;> omega
  · intro pc lo hi
    unfold rankA64; split_ifs <;> omega
  · intro pc lo hi
    unfold rankA64; split_ifs <;> omega
  · unfold rankA64; split_ifs <;> omega

private theorem rank_bounded (a : Nat → Nat) (pc : Nat)
    (yesWidth : a 12 ≤ a 11 + 16) (noWidth : a 15 ≤ a 14 + 16) : rankA64 a pc < 11 := by
  unfold rankA64
  split_ifs <;> omega

private theorem a64_site_quiet (site : Site p runtime entry) {code}
    {start finish : A64Emitter × OpsState}
    (h : A64History (site.ops 27#u8).val (site.ops 27#u8).val.length start finish)
    (plan : A64Plan h) (patched : A64Patched plan.fixups finish.2.fix_pos.val.length code)
    (size : finish.1.buf.val.length ≤ 340)
    (recorded : ∀ i : Usize, i.val < 17 →
      encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 (site.ops 27#u8) i 0#u32 =
        ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2))
    (layout : A64Layout (site.ops 27#u8).val code h.addr h.pending) :
    ∃ quiet : QuietLayout (a64RedsBackend code) (site.byteCosts h.addr) (h.addr 0) 11,
        quiet.inside (h.addr 3) ∧ quiet.inside (h.addr 8) ∧ quiet.inside (h.addr 9) ∧ quiet.rank (h.addr 3) = 8 := by
  let a := h.addr
  have limit (i : Nat) (hi : i ≤ 17) : a i ≤ 340 := by
    have order := h.addr_mono (i := i) (j := 17) hi (by change 17 ≤ 17; omega)
    change a i ≤ (h.atOp 17).1.buf.val.length at order
    have last : h.atOp 17 = finish := h.last
    rw [last] at order
    omega
  have after (i j : Nat) (ij : i ≤ j) (valid : j ≤ 17) : a i ≤ a j := h.addr_mono ij valid
  have space : 356 ≤ U32.max := by scalar_tac
  obtain ⟨cmpWidth, cmpStep⟩ := cmp_span h plan patched (i := 3#usize) rfl
    (by change a 3 + 4 ≤ U32.max; have := limit 3 (by omega); omega) (recorded 3#usize (by change 3 < 17; decide))
  obtain ⟨yesWords, yesBound, yesWidth, yesStep⟩ := move_span h plan patched (i := 11#usize) rfl
    (by change a 11 + 16 ≤ U32.max; have := limit 11 (by omega); omega) (recorded 11#usize (by change 11 < 17; decide))
  obtain ⟨noWords, noBound, noWidth, noStep⟩ := move_span h plan patched (i := 14#usize) rfl
    (by change a 14 + 16 ≤ U32.max; have := limit 14 (by omega); omega) (recorded 14#usize (by change 14 < 17; decide))
  obtain ⟨loadWidth, loadStep⟩ := load_span h plan patched (i := 8#usize) rfl
    (by change a 8 + 4 ≤ U32.max; have := limit 8 (by omega); omega)
    (recorded 8#usize (by change 8 < 17; decide))
  change a 8 < a 9 at loadWidth
  change a 4 = a 3 + 4 at cmpWidth
  change a 12 = a 11 + 4 * yesWords at yesWidth
  change a 15 = a 14 + 4 * noWords at noWidth
  have atEnd : a 16 = code.length :=
    (layout.label 16 4#u32 rfl).2.2.symm.trans (A64Recorded.end_address h plan patched)
  obtain ⟨_, _, _, _, _, _, branchWidth, _⟩ := layout.jcc 4 .Ne 2#u32 rfl
  change a 5 = a 4 + 4 at branchWidth
  have jump5 := A64Recorded.jump_width h (i := 5) (l := 3#u32) rfl
  have jump12 := A64Recorded.jump_width h (i := 12) (l := 4#u32) rfl
  have jump15 := A64Recorded.jump_width h (i := 15) (l := 4#u32) rfl
  have order : a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 11 ∧ a 12 < a 14 ∧ a 15 < a 16 := by
    change a 6 = a 5 + 4 at jump5
    change a 13 = a 12 + 4 at jump12
    change a 16 = a 15 + 4 at jump15
    have := after 6 11 (by omega) (by omega)
    have := after 13 14 (by omega) (by omega)
    omega
  have beforeHot : a 0 < a 3 := by
    obtain ⟨_, _, _, _, _, _, width, _⟩ := layout.jcc 1 .Le 1#u32 rfl
    have first := after 0 1 (by decide) (by decide)
    have label : a 3 = a 2 := (layout.label 2 0#u32 rfl).2.2
    change a 2 = a 1 + 4 at width
    omega
  have coldOrder : a 5 < a 8 ∧ a 8 < a 9 ∧ a 9 < a 11 := by
    have jump9 := A64Recorded.jump_width h (i := 9) (l := 0#u32) rfl
    change a 6 = a 5 + 4 at jump5
    change a 10 = a 9 + 4 at jump9
    have := after 6 8 (by decide) (by decide)
    have := after 10 11 (by decide) (by decide)
    omega
  have yesLabel : a 11 = a 10 := (layout.label 10 2#u32 rfl).2.2
  have noLabel : a 14 = a 13 := (layout.label 13 3#u32 rfl).2.2
  obtain ⟨rankAt0, rankAt3, rankAt4, rankAt5, rankAt8, rankAt9, rankYes, rankNo, rankEnd⟩ :=
    rank_facts a beforeHot order coldOrder (by omega) (by omega)
  have rankYesEntry : rankA64 a (a 11) < 6 := by rw [rankYes _ (by omega) (by omega)]; omega
  have rankNoEntry : rankA64 a (a 14) < 6 := by rw [rankNo _ (by omega) (by omega)]; omega
  have ordinary {s t : A64St} (inside : hotA64 a s.pc) (free : site.byteCosts a s.pc = none)
      (moved : A64Ordinary code s t) : hotA64 a t.pc ∧ rankA64 a t.pc < rankA64 a s.pc := by
    rcases inside with init | compare | cond | jmpNo | yes | no | done | restore | retry
    · simp [Site.byteCosts, init] at free
    · have next : t.pc = a 4 := cmpStep s t compare moved
      simp [hotA64, next, compare, rankAt4, rankAt3]
    · have tested := branch_pc layout (i := 4) (cc := .Ne) (label := 2#u32) (dest := 10)
        rfl rfl cond moved
      change t.pc = a 5 ∨ t.pc = a 10 at tested
      rcases tested with dest | dest
      · simp [hotA64, dest, cond, rankAt5, rankAt4]
      · rw [← yesLabel] at dest
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by omega⟩)))), ?_⟩
        rw [dest, cond, rankAt4]
        omega
    · have dest := jump_pc layout (i := 5) (label := 3#u32) (dest := 13) rfl rfl jmpNo moved
      change t.pc = a 13 at dest
      rw [← noLabel] at dest
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by omega⟩))))), ?_⟩
      rw [dest, jmpNo, rankAt5]
      exact rankNoEntry
    · obtain ⟨k, pos, within⟩ := yes
      by_cases last : s.pc = a 12
      · have dest := jump_pc layout (i := 12) (label := 4#u32) (dest := 16) rfl rfl last moved
        change t.pc = a 16 at dest
        refine ⟨by simp [hotA64, dest], ?_⟩
        rw [dest, rankEnd, rankYes _ (by omega) within]
        omega
      · have advance := yesStep k (by omega) s t pos moved
        have withinNext : t.pc ≤ a 12 := by omega
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, withinNext⟩)))), ?_⟩
        rw [rankYes _ (by omega) withinNext, rankYes _ (by omega) within]
        omega
    · obtain ⟨k, pos, within⟩ := no
      by_cases last : s.pc = a 15
      · have dest := jump_pc layout (i := 15) (label := 4#u32) (dest := 16) rfl rfl last moved
        change t.pc = a 16 at dest
        refine ⟨by simp [hotA64, dest], ?_⟩
        rw [dest, rankEnd, rankNo _ (by omega) within]
        omega
      · have advance := noStep k (by omega) s t pos moved
        have withinNext : t.pc ≤ a 15 := by omega
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, withinNext⟩))))), ?_⟩
        rw [rankNo _ (by omega) withinNext, rankNo _ (by omega) within]
        omega
    · obtain ⟨_, _, fetched, decoded, _, executed⟩ := moved
      exact (no_a64_end_step (done.trans atEnd) (a64_step fetched decoded executed)).elim
    · have next : t.pc = a 9 := loadStep s t restore moved
      simp [hotA64, next, restore, rankAt9, rankAt8]
    · have dest := jump_pc layout (i := 9) (label := 0#u32) (dest := 2) rfl rfl retry moved
      change t.pc = a 2 at dest
      have hotLabel : a 3 = a 2 := (layout.label 2 0#u32 rfl).2.2
      rw [← hotLabel] at dest
      simp [hotA64, dest, retry, rankAt3, rankAt9]
  refine ⟨⟨hotA64 a, Or.inl rfl, rankA64 a, ?_, ?_, ?_⟩,
    by change hotA64 a (a 3); simp only [hotA64, true_or, or_true],
    by change hotA64 a (a 8); simp only [hotA64, true_or, or_true],
    by change hotA64 a (a 9); simp only [hotA64, or_true], rankAt3⟩
  · intro pc
    exact rank_bounded a pc (by omega) (by omega)
  · intro s t inside moved
    generalize eq : (none : Option Mach.Obs) = event at moved
    cases moved with
    | ordinary free step => exact (ordinary inside free step).1
    | @check _ cost taken whereCost checked =>
      cases taken
      · have entryPC : s.pc = a 0 := by
          change site.byteCosts a s.pc = some cost at whereCost
          unfold Site.byteCosts at whereCost
          split at whereCost
          · assumption
          · cases whereCost
        have arrived := debit_fallthrough site h.firstPending layout entryPC checked
        exact Or.inr (Or.inl arrived)
      · cases eq
  · intro s t inside moved
    generalize eq : (none : Option Mach.Obs) = event at moved
    cases moved with
    | ordinary free step =>
      have shrinks := (ordinary inside free step).2
      change site.byteCosts a s.pc = none at free
      change rankA64 a t.pc + (if (site.byteCosts a s.pc).isSome then 2 else 1) ≤ rankA64 a s.pc
      rw [free]
      exact shrinks
    | @check _ cost taken whereCost checked =>
      cases taken
      · have entryPC : s.pc = a 0 := by
          change site.byteCosts a s.pc = some cost at whereCost
          unfold Site.byteCosts at whereCost
          split at whereCost
          · assumption
          · cases whereCost
        have arrived := debit_fallthrough site h.firstPending layout entryPC checked
        change site.byteCosts a s.pc = some cost at whereCost
        change rankA64 a t.pc + (if (site.byteCosts a s.pc).isSome then 2 else 1) ≤ rankA64 a s.pc
        rw [whereCost, arrived, entryPC, rankAt3, rankAt0]
        rfl
      · cases eq

private theorem site_unfused (site : Site p runtime entry) (i : Nat) (d s : U8) :
    (site.ops 27#u8).val[i]? ≠ some (mach.MachOp.MovRR d s) := by
  intro impossible
  have bounded : i < 17 := getSome_lt impossible
  interval_cases i <;> change some _ = some (mach.MachOp.MovRR d s) at impossible <;> cases impossible

set_option maxRecDepth 2048 in
/-- The AArch64 emitter constructs the quiet graph, including cold reload and
each word of the up-to-four-instruction return value materialization. -/
theorem Site.a64_quiet_layout (site : Site p runtime entry) :
    ∃ out e address pending,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 16 = e.buf.val.length ∧ pending 0 = none ∧
      A64Layout (site.ops 27#u8).val e.buf.val address pending ∧
      ∃ quiet : QuietLayout (a64RedsBackend e.buf.val) (site.byteCosts address) (address 0) 11,
        quiet.inside (address 3) ∧ quiet.inside (address 8) ∧ quiet.inside (address 9) ∧ quiet.rank (address 3) = 8 := by
  obtain ⟨out, e, _, _, _, emitted, valid, size, history, plan, patched, layout, recorded⟩ :=
    A64Recorded.a64_emit_ops_recorded ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32
      (a64Fragment site) (site_unfused site) (labels site _) (by change 340 < U32.max; scalar_tac)
      (by change 340 < 1048576; decide)
  have final := A64Recorded.end_address history plan patched
  have label := (layout.label 16 4#u32 rfl).2.2
  exact ⟨out, e, history.addr, history.pending, emitted, valid, label.symm.trans final, history.firstPending, layout,
    a64_site_quiet site history plan patched size recorded layout⟩

end BeamcProofs.Sim.SsaToMach.CheckedBlock
