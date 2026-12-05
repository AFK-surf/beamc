import BeamcProofs.Sim.SsaToMach.CheckedQuietLayout
import BeamcProofs.Sim.MachToIsa.X86RecordedLayout

set_option maxHeartbeats 350000

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std Result beamc_core
open BeamcProofs.X86
open BeamcProofs.Spec
open encode.x86_64 (OpsState)
open CycleReductions (x86_jump_pc x86_check_pc)

private theorem cmp_span {ops : Slice mach.MachOp} {start finish : Em × OpsState}
    (h : X86History ops.val ops.val.length start finish) (plan : X86Plan h)
    {code} (patched : X86Patched plan finish.2.fix_pos.val.length code)
    {i : Usize} (row : ops.val[i.val]? = some (.CmpRI 1#u8 0#i32))
    (room : (h.atOp i.val).1.buf.val.length + 7 ≤ U32.max)
    (run : encode.x86_64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)) :
    h.addr (i.val + 1) = h.addr i.val + 4 ∧
      ∀ s t : X86St, s.pc = h.addr i.val → X86Ordinary code s t → t.pc = h.addr (i.val + 1) := by
  obtain ⟨bs, ⟨out, step, image⟩, size, decoded⟩ := cmp_ri_spec (h.atOp i.val).1 1#u8 0#i32 room
  have selected : encode.x86_64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, out, (h.atOp i.val).2) := by
    simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ row, bind_ok, step]
  have same := congrArg (fun s : Usize × Em × OpsState => s.2.1)
    (Result.ok_injective (run.symm.trans selected))
  change (h.atOp (i.val + 1)).1 = out at same
  rw [← same] at image
  obtain ⟨fetched, next⟩ := X86Recorded.straight_bytes h plan patched row trivial image
  change bs.length = 4 at size
  refine ⟨next.trans (congrArg (h.addr i.val + ·) size), ?_⟩
  intro s t pc ordinary
  obtain ⟨bytes, inst, hf, hd, _, executed⟩ := ordinary
  have sameBytes := x86_decode_boundary hf hd (pc.symm ▸ fetched) decoded
  obtain ⟨rfl, rfl⟩ := sameBytes
  rw [x86_linear_pc ?_ executed, pc, next]
  decide

private theorem move_span {ops : Slice mach.MachOp} {start finish : Em × OpsState}
    (h : X86History ops.val ops.val.length start finish) (plan : X86Plan h)
    {code} (patched : X86Patched plan finish.2.fix_pos.val.length code)
    {i : Usize} {value : U64} (row : ops.val[i.val]? = some (.MovRI 0#u8 value))
    (room : (h.atOp i.val).1.buf.val.length + 10 ≤ U32.max)
    (run : encode.x86_64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)) :
    h.addr i.val < h.addr (i.val + 1) ∧
      ∀ s t : X86St, s.pc = h.addr i.val → X86Ordinary code s t → t.pc = h.addr (i.val + 1) := by
  obtain ⟨bs, inst, ⟨out, step, image⟩, _, decoded, _, move⟩ :=
    mov_ri_spec (h.atOp i.val).1 0#u8 value room
  have selected : encode.x86_64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i 0#u32 =
      ok (1#usize, out, (h.atOp i.val).2) := by
    simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ row, bind_ok, step]
  have same := congrArg (fun s : Usize × Em × OpsState => s.2.1)
    (Result.ok_injective (run.symm.trans selected))
  change (h.atOp (i.val + 1)).1 = out at same
  rw [← same] at image
  obtain ⟨fetched, next⟩ := X86Recorded.straight_bytes h plan patched row trivial image
  have nonempty : bs ≠ [] := by rintro rfl; cases decoded
  have width := List.length_pos_iff.mpr nonempty
  refine ⟨by omega, ?_⟩
  intro s t pc ordinary
  obtain ⟨bytes, other, hf, hd, _, executed⟩ := ordinary
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary hf hd (pc.symm ▸ fetched) decoded
  rw [x86_mov_ordinary_pc move executed, pc, next]

private theorem jump_pc {ops code address i label dest}
    (layout : X86Layout ops code address) (row : ops[i]? = some (.Jmp label))
    (target : LabelAt ops label dest) {s t : X86St}
    (atBranch : s.pc = address i) (stepped : X86Ordinary code s t) :
    t.pc = address dest := by
  obtain ⟨bs, a, b, c, d, atBytes, decoded, lands⟩ := layout.jmp _ _ row
  obtain ⟨bytes, inst, fetched, hd, _, executed⟩ := stepped
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary fetched hd (atBranch.symm ▸ atBytes) decoded
  exact x86_jump_pc executed (atBranch.symm ▸ lands _ target)

private theorem branch_pc {ops code address i cc label dest}
    (layout : X86Layout ops code address) (row : ops[i]? = some (.Jcc cc label))
    (target : LabelAt ops label dest) {s t : X86St}
    (atBranch : s.pc = address i) (stepped : X86Ordinary code s t) :
    t.pc = address (i + 1) ∨ t.pc = address dest := by
  obtain ⟨bs, a, b, c, d, atBytes, decoded, next, lands⟩ := layout.jcc _ _ _ row
  obtain ⟨bytes, inst, fetched, hd, _, executed⟩ := stepped
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary fetched hd (atBranch.symm ▸ atBytes) decoded
  rw [next, ← atBranch]
  exact x86_jcc_targets executed (atBranch.symm ▸ lands _ target)

private theorem debit_fallthrough (site : Site p runtime entry) {code address}
    (layout : X86Layout (site.ops 14#u8).val code address) {s t : X86St} {cost}
    (entryPC : s.pc = address 0) (check : X86Reduction code s cost false t) :
    t.pc = address 3 := by
  obtain ⟨sub, subAt, next, _, subSpec⟩ :=
    layout.straight 0 (.AluRI .Sub 14#u8 site.debit) rfl trivial
  have subDecode := subSpec site.debit rfl
  obtain ⟨branch, a, b, c, d, branchAt, branchDecode, afterBranch, _⟩ := layout.jcc 1 .Le 1#u32 rfl
  have hot := layout.label 2 0#u32 rfl
  obtain ⟨s1, s2, opcode, imm, x, y, z, w, _, _, gotSub, decodedSub, gotBranch,
    decodedBranch, falls, executed⟩ := check
  obtain ⟨rfl, _⟩ := x86_decode_boundary gotSub decodedSub (entryPC.symm ▸ subAt) subDecode
  have branchPC : s.pc + s1.length = address 1 := entryPC ▸ next.symm
  obtain ⟨rfl, _⟩ := x86_decode_boundary gotBranch decodedBranch (branchPC.symm ▸ branchAt) branchDecode
  have ended := x86_check_pc executed falls
  change t.pc = s.pc + s1.length + s2.length at ended
  rw [ended, branchPC, ← afterBranch, ← hot]

private def hotX86 (a : Nat → Nat) (pc : Nat) : Prop :=
  pc = a 0 ∨ pc = a 3 ∨ pc = a 4 ∨ pc = a 5 ∨ pc = a 11 ∨ pc = a 12 ∨
    pc = a 14 ∨ pc = a 15 ∨ pc = a 16

private def rankX86 (a : Nat → Nat) (pc : Nat) : Nat :=
  if pc ≤ a 3 then 5
  else if pc ≤ a 4 then 4
  else if pc ≤ a 5 then 3
  else if pc = a 11 ∨ pc = a 14 then 2
  else if pc = a 12 ∨ pc = a 15 then 1
  else 0

private theorem x86_site_quiet (site : Site p runtime entry) {code}
    {start finish : Em × OpsState}
    (h : X86History (site.ops 14#u8).val (site.ops 14#u8).val.length start finish)
    (plan : X86Plan h) (patched : X86Patched plan finish.2.fix_pos.val.length code)
    (size : finish.1.buf.val.length ≤ 170)
    (recorded : ∀ i : Usize, i.val < 17 →
      encode.x86_64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 (site.ops 14#u8) i 0#u32 =
        ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2))
    (layout : X86Layout (site.ops 14#u8).val code h.addr) :
    Nonempty (QuietLayout (x86RedsBackend code) (site.byteCosts h.addr) (h.addr 0) 6) := by
  let a := h.addr
  have limit (i : Nat) (hi : i ≤ 17) : a i ≤ 170 := by
    have order := h.addr_mono (i := i) (j := 17) hi (by change 17 ≤ 17; omega)
    change a i ≤ (h.atOp 17).1.buf.val.length at order
    have last : h.atOp 17 = finish := h.last
    rw [last] at order
    omega
  have after (i j : Nat) (ij : i ≤ j) (valid : j ≤ 17) : a i ≤ a j :=
    h.addr_mono ij valid
  have space : 180 ≤ U32.max := by scalar_tac
  obtain ⟨cmpWidth, cmpStep⟩ := cmp_span h plan patched (i := 3#usize) rfl
    (by change a 3 + 7 ≤ U32.max; have := limit 3 (by omega); omega) (recorded 3#usize (by change 3 < 17; decide))
  obtain ⟨yesWidth, yesStep⟩ := move_span h plan patched (i := 11#usize) rfl
    (by change a 11 + 10 ≤ U32.max; have := limit 11 (by omega); omega) (recorded 11#usize (by change 11 < 17; decide))
  obtain ⟨noWidth, noStep⟩ := move_span h plan patched (i := 14#usize) rfl
    (by change a 14 + 10 ≤ U32.max; have := limit 14 (by omega); omega) (recorded 14#usize (by change 14 < 17; decide))
  change a 4 = a 3 + 4 at cmpWidth
  change a 11 < a 12 at yesWidth
  change a 14 < a 15 at noWidth
  have atEnd : a 16 = code.length := by
    have finish := X86Recorded.end_address h plan patched
    have exitLabel := layout.label 16 4#u32 rfl
    exact exitLabel.symm.trans finish
  obtain ⟨branch, _, _, _, _, _, decoded, branchWidth, _⟩ := layout.jcc 4 .Ne 2#u32 rfl
  change a 5 = a 4 + branch.length at branchWidth
  have notEmpty : branch ≠ [] := by rintro rfl; cases decoded
  have bp := List.length_pos_iff.mpr notEmpty
  have jump5 := X86Recorded.jump_width h (i := 5) (l := 3#u32) rfl
  have jump12 := X86Recorded.jump_width h (i := 12) (l := 4#u32) rfl
  have jump15 := X86Recorded.jump_width h (i := 15) (l := 4#u32) rfl
  have order : a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 11 ∧ a 11 < a 12 ∧
      a 12 < a 14 ∧ a 14 < a 15 ∧ a 15 < a 16 := by
    change a 6 = a 5 + 5 at jump5
    change a 13 = a 12 + 5 at jump12
    change a 16 = a 15 + 5 at jump15
    have := after 6 11 (by omega) (by omega)
    have := after 13 14 (by omega) (by omega)
    omega
  have yesLabel : a 11 = a 10 := layout.label 10 2#u32 rfl
  have noLabel : a 14 = a 13 := layout.label 13 3#u32 rfl
  have rankAt3 : rankX86 a (a 3) = 5 := by simp [rankX86]
  have rankAt4 : rankX86 a (a 4) = 4 := by simp [rankX86, Nat.not_le.mpr order.1]
  have rankAt5 : rankX86 a (a 5) = 3 := by
    have b : ¬ a 5 ≤ a 3 := by omega
    simp [rankX86, b, Nat.not_le.mpr order.2.1]
  have tail (pc : Nat) (downstream : a 5 < pc) :
      rankX86 a pc = if pc = a 11 ∨ pc = a 14 then 2 else if pc = a 12 ∨ pc = a 15 then 1 else 0 := by
    have none3 : ¬ pc ≤ a 3 := by omega
    have none4 : ¬ pc ≤ a 4 := by omega
    simp [rankX86, none3, none4, Nat.not_le.mpr downstream]
  have rankYes : rankX86 a (a 11) = 2 := by rw [tail _ (by omega)]; simp
  have rankNo : rankX86 a (a 14) = 2 := by rw [tail _ (by omega)]; simp
  have rankYesJump : rankX86 a (a 12) = 1 := by
    rw [tail _ (by omega)]
    simp [show a 12 ≠ a 11 by omega, show a 12 ≠ a 14 by omega]
  have rankNoJump : rankX86 a (a 15) = 1 := by
    rw [tail _ (by omega)]
    simp [show a 15 ≠ a 11 by omega, show a 15 ≠ a 14 by omega]
  have rankEnd : rankX86 a (a 16) = 0 := by
    rw [tail _ (by omega)]
    simp [show a 16 ≠ a 11 by omega, show a 16 ≠ a 14 by omega,
      show a 16 ≠ a 12 by omega, show a 16 ≠ a 15 by omega]
  have ordinary {s t : X86St} (inside : hotX86 a s.pc) (free : site.byteCosts a s.pc = none)
      (moved : X86Ordinary code s t) : hotX86 a t.pc ∧ rankX86 a t.pc < rankX86 a s.pc := by
    rcases inside with init | compare | cond | jmpNo | movYes | jmpYes | movNo | jmpDone | done
    · simp [Site.byteCosts, init] at free
    · have next : t.pc = a 4 := cmpStep s t compare moved
      simp [hotX86, next, compare, rankAt4, rankAt3]
    · have tested := branch_pc layout (i := 4) (cc := .Ne) (label := 2#u32) (dest := 10)
        rfl rfl cond moved
      change t.pc = a 5 ∨ t.pc = a 10 at tested
      rcases tested with dest | dest
      · simp [hotX86, dest, cond, rankAt5, rankAt4]
      · rw [← yesLabel] at dest
        simp [hotX86, dest, cond, rankYes, rankAt4]
    · have dest := jump_pc layout (i := 5) (label := 3#u32) (dest := 13) rfl rfl jmpNo moved
      change t.pc = a 13 at dest
      rw [← noLabel] at dest
      simp [hotX86, dest, jmpNo, rankNo, rankAt5]
    · have next : t.pc = a 12 := yesStep s t movYes moved
      simp [hotX86, next, movYes, rankYesJump, rankYes]
    · have dest := jump_pc layout (i := 12) (label := 4#u32) (dest := 16) rfl rfl jmpYes moved
      change t.pc = a 16 at dest
      simp [hotX86, dest, jmpYes, rankEnd, rankYesJump]
    · have next : t.pc = a 15 := noStep s t movNo moved
      simp [hotX86, next, movNo, rankNoJump, rankNo]
    · have dest := jump_pc layout (i := 15) (label := 4#u32) (dest := 16) rfl rfl jmpDone moved
      change t.pc = a 16 at dest
      simp [hotX86, dest, jmpDone, rankEnd, rankNoJump]
    · obtain ⟨_, _, fetched, decoded, _, executed⟩ := moved
      exact (no_x86_end_step (done.trans atEnd) (x86_step fetched decoded executed)).elim
  refine ⟨⟨hotX86 a, Or.inl rfl, rankX86 a, ?_, ?_, ?_⟩⟩
  · intro pc
    unfold rankX86
    split_ifs <;> decide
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
        have arrived := debit_fallthrough site layout entryPC checked
        exact Or.inr (Or.inl arrived)
      · cases eq
  · intro s t inside moved free
    generalize eq : (none : Option Mach.Obs) = event at moved
    cases moved with
    | ordinary _ step => exact (ordinary inside free step).2
    | check someCost _ => rw [free] at someCost; cases someCost

/-- The x86 emitter constructs the checked block's hot instruction graph. -/
theorem Site.x86_quiet_layout (site : Site p runtime entry) :
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 16 = e.buf.val.length ∧
      X86Layout (site.ops 14#u8).val e.buf.val address ∧
      Nonempty (QuietLayout (x86RedsBackend e.buf.val) (site.byteCosts address) (address 0) 6) := by
  obtain ⟨out, e, _, _, _, emitted, valid, size, history, plan, patched, layout, recorded⟩ :=
    X86Recorded.x86_emit_ops_recorded ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32
      (x86Fragment site) (labels site _) (by change 170 < U32.max; scalar_tac)
      (by change 170 < 2147483648; decide)
  have final := X86Recorded.end_address history plan patched
  have label := layout.label 16 4#u32 rfl
  exact ⟨out, e, history.addr, emitted, valid, label.symm.trans final, layout,
    x86_site_quiet site history plan patched size recorded layout⟩

end BeamcProofs.Sim.SsaToMach.CheckedBlock
