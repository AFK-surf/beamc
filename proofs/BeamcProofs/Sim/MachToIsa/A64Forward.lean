/- Forward simulation from the byte layout of the AArch64 integer fragment. -/
import BeamcProofs.Sim.MachToIsa.A64EmitPass
import BeamcProofs.Sim.MachToIsa.A64Cond

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- The byte layout after branch fixups, with a deferred move at the second
source instruction of each fused pair.
Only satisfiable for op lists without call, return, frame or runtime ops: `straight` covers
every `Straight` op and asks its bytes for the effect `effOp op`, the identity on those ops.
For functions with such ops use the local layout (`LocalLayout.lean`). -/
structure A64Layout (ops : List mach.MachOp) (code : List Std.U8)
    (addr : Nat → Nat) (pending : Nat → A64PendingMove) : Prop where
  label : ∀ i l, LabelAt ops l i →
    pending i = none ∧ pending (i + 1) = none ∧ addr (i + 1) = addr i
  straight : ∀ i op, ops[i]? = some op → Straight op → ∃ ws,
    CodeAt code (addr i) ws ∧ addr (i + 1) = addr i + 4 * ws.length ∧
    A64StraightEffect op (pending i) (pending (i + 1)) ws ∧
    (pending i = none → A64DebitEncoding op ws)
  jmp : ∀ i l, ops[i]? = some (.Jmp l) → pending i = none ∧ ∃ w d,
    fetch32 code (addr i) = some w ∧ decodeA64 w = some (.branch false d) ∧
    ∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)
  jcc : ∀ i c l, ops[i]? = some (.Jcc c l) → pending i = none ∧ pending (i + 1) = none ∧ ∃ w d,
    fetch32 code (addr i) = some w ∧ decodeA64 w = some (.bcond (condBits c) d) ∧
    addr (i + 1) = addr i + 4 ∧
    ∀ k, LabelAt ops l k → brTarget (addr i) d.toInt = some (addr k)

/-- Address-map correspondence and agreement on registers and readable flags. -/
def A64Match (addr : Nat → Nat) (m : MState) (s : A64St) : Prop :=
  s.pc = addr m.pc ∧ RegsRel m s

def A64RegsAt (p : A64PendingMove) (m : MState) (s : A64St) : Prop :=
  match p with
  | none => RegsRel m s
  | some (d, a) => ∃ before : MState, RegsRel before s ∧ m = before.set d.val (before.regs a.val)

/-- At the second source op of a fused pair, the source has already performed
the move and the target registers still contain their pre-move values. -/
def A64FusedMatch (addr : Nat → Nat) (pending : Nat → A64PendingMove) (m : MState) (s : A64St) : Prop :=
  s.pc = addr m.pc ∧ A64RegsAt (pending m.pc) m s

theorem a64_fused_match_boundary {addr pending m s} (h : pending m.pc = none) :
    A64FusedMatch addr pending m s ↔ A64Match addr m s := by
  simp [A64FusedMatch, A64Match, A64RegsAt, h]

private theorem a64_run_straight {code p ws op before after m s}
    (h : A64StraightEffect op before after ws) (hc : CodeAt code p ws) (hp : s.pc = p)
    (hr : A64RegsAt before m s) (hen : EffPre op m) :
    ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = p + 4 * ws.length ∧
      A64RegsAt after ((effOp op m).adv) s' := by
  cases h with
  | ordinary h => exact h code p s m hc hp hr hen
  | defer => exact ⟨s, Star.refl _, by simpa using hp, m.adv, hr, rfl⟩
  | fused h =>
    obtain ⟨pre, hpre, rfl⟩ := hr
    exact h code p s pre hc hp hpre hen

private theorem a64_straight_match {ops code addr pending} (h : A64Layout ops code addr pending)
    {op m s} (hi : ops[m.pc]? = some op) (hop : Straight op)
    (hs : A64FusedMatch addr pending m s) (hen : EffPre op m) :
    ∃ s', Star (a64LTS code) s [] s' ∧ A64FusedMatch addr pending ((effOp op m).adv) s' := by
  obtain ⟨ws, hcode, hlen, hblock, _⟩ := h.straight _ _ hi hop
  obtain ⟨s', hrun, hpc, hr⟩ := a64_run_straight hblock hcode hs.1 hs.2 hen
  have hp : ((effOp op m).adv).pc = m.pc + 1 := by simp [MState.adv]
  exact ⟨s', hrun, hp.symm ▸ hpc.trans hlen.symm, hp.symm ▸ hr⟩

theorem sim_a64_of_layout {ops code addr pending} (h : A64Layout ops code addr pending) :
    SimMachToIsa (machLTS ops) (a64LTS code) (A64FusedMatch addr pending) := by
  constructor
  · intro m s hs e m' he
    obtain ⟨rfl, hstep⟩ := he
    cases hstep with
    | label hl =>
      obtain ⟨hb, ha, haddr⟩ := h.label _ _ hl
      have hr := (a64_fused_match_boundary hb).mp hs
      exact ⟨s, Star.refl _, (a64_fused_match_boundary ha).mpr ⟨hr.1.trans haddr.symm, hr.2⟩⟩
    | movRR hl _ _ | movFF hl _ _ | movFG hl _ _ | movGF hl _ _
    | movRI hl _ | aluRR hl _ _ | aluRI hl _ | shift hl _ | load hl _ _ | store hl _ _ | loadF hl _ _ | storeF hl _ _ | lea hl _ _
    | cmpRR hl _ _ | cmpRI hl _ | mulOvf hl _ _ | bswap hl _ | rorRI hl _ | leaSym hl _ | primDesc hl _ =>
      exact a64_straight_match h hl trivial hs trivial
    | divRem hl hdef =>
      exact a64_straight_match h hl trivial hs hdef
    | loadIdx hl _ _ _ hsz =>
      exact a64_straight_match h hl trivial hs hsz
    | floatNeg hl _ _ hdef =>
      exact a64_straight_match h hl trivial hs hdef
    | floatCmp hl _ _ =>
      exact a64_straight_match h hl trivial hs trivial
    | floatBin hl _ _ _ hen =>
      exact a64_straight_match h hl trivial hs hen
    | floatSqrt hl _ _ hen =>
      exact a64_straight_match h hl trivial hs hen
    | intToFloat hl _ _ =>
      exact a64_straight_match h hl trivial hs trivial
    | floatToInt hl _ _ hvalid =>
      exact a64_straight_match h hl trivial hs hvalid
    | setCC hl _ hc =>
      obtain ⟨s', run, rel⟩ := a64_straight_match h hl trivial hs (by simp [EffPre, hc])
      simp only [effOp, hc] at rel
      exact ⟨s', run, rel⟩
    | jmp hj ht =>
      obtain ⟨hb, w, d, hf, hd, htgt⟩ := h.jmp _ _ hj
      have hr := (a64_fused_match_boundary hb).mp hs
      have hpc := hr.1
      exact ⟨{ s with pc := _ }, star_one (a64_step (hpc.symm ▸ hf) hd
        (ExecA64.branch (hpc.symm ▸ htgt _ ht))),
        (a64_fused_match_boundary (h.label _ _ ht).1).mpr ⟨rfl, hr.2⟩⟩
    | jccTaken hj hc ht =>
      obtain ⟨hb, _, w, d, hf, hd, _, htgt⟩ := h.jcc _ _ _ hj
      have hr := (a64_fused_match_boundary hb).mp hs
      have hpc := hr.1
      have hc' := a64_condition hr.2 hc
      exact ⟨{ s with pc := _ }, star_one (a64_step (hpc.symm ▸ hf) hd
        (ExecA64.bcondTaken hc' (hpc.symm ▸ htgt _ ht))),
        (a64_fused_match_boundary (h.label _ _ ht).1).mpr ⟨rfl, hr.2⟩⟩
    | jccNot hj hc =>
      obtain ⟨hb, ha, w, d, hf, hd, hnext, _⟩ := h.jcc _ _ _ hj
      have hr := (a64_fused_match_boundary hb).mp hs
      have hpc := hr.1
      have hc' := a64_condition hr.2 hc
      exact ⟨s.adv, star_one (a64_step (hpc.symm ▸ hf) hd (ExecA64.bcondNot hc')),
        (a64_fused_match_boundary ha).mpr
          ⟨by change s.pc + 4 = addr (m.pc + 1); rw [hpc, hnext], hr.2⟩⟩
  · intro _ _ _ _ hfin
    exact False.elim hfin

end BeamcProofs.Sim
