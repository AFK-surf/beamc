/-
L1 (stage 101, Route B): liveness in the padded function `u` around a chain.

Every value live in `u` is a value of `f` (below the first fresh value), and liveness passes back
over the padding rows, which define nothing.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideShared
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Live

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Live

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open BeamcProofs.Sim.SsaToMach.StackMapCheck
open BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep (TransferTotal)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain RowsAt Chains Code Shared

variable {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}

/-- The values `f`'s rows and terminators read are below its value count. -/
def FUses (f : ssa.SsaFunction) : Prop :=
  ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, ∀ uses, lower_rt.instr_uses ins newVals = ok uses →
      ∀ y ∈ uses.val, y.val < f.val_types.val.length) ∧
    (∀ uses, lower_rt.term_uses blk.term newVals = ok uses → ∀ y ∈ uses.val, y.val < f.val_types.val.length)

theorem Tri.pad_mem {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : ∀ x ∈ pad, x ∈ old ∨ x = hc := by
  induction r with
  | nil => intro x h; cases h
  | keep i _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases ih x h with h' | h'
      · exact .inl (List.mem_append_left _ h')
      · exact .inr h'
    · simp only [List.mem_singleton] at h; subst h; exact .inl (by simp)
  | split i chunk types n0 _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases ih x h with h' | h'
      · exact .inl (List.mem_append_left _ h')
      · exact .inr h'
    · simp only [padOf, List.mem_append, List.mem_replicate, List.mem_singleton] at h
      rcases h with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
      · exact .inr rfl
      · exact .inl (by simp)
      · exact .inr rfl

theorem mem_ids {vs : List ssa.ValId} {v : Nat} (h : v ∈ ids vs) : ∃ y ∈ vs, y.val = v := by
  unfold ids at h
  simpa using h

/-- **A value live in `u` is a value of `f`.** -/
theorem live_below (s : Setup p slot f g u) (fu : FUses f) {b k v : Nat} (h : LiveAt u b k v) :
    v < f.val_types.val.length := by
  induction h with
  | @use b k blk ins uses v hblk hins huses hv =>
    obtain ⟨y, hy, rfl⟩ := mem_ids hv
    have hu : b < u.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hg : b < g.blocks.val.length := by rw [← s.ulen]; exact hu
    have hb : b < f.blocks.val.length := by rw [← s.glen]; exact hg
    have be : blk = u.blocks.val[b] := (Option.some.inj ((List.getElem?_eq_getElem hu).symm.trans hblk)).symm
    subst be
    rcases Live.Tri.pad_mem (s.tri hb hg hu) ins (List.mem_of_getElem? hins) with hold | rfl
    · exact (fu b _ (List.getElem?_eq_getElem hb)).1 ins hold uses huses y hy
    · simp [lower_rt.instr_uses, hc] at huses
      subst huses
      simp at hy
  | @term b blk tuses v hblk htu hv =>
    obtain ⟨y, hy, rfl⟩ := mem_ids hv
    have hu : b < u.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hg : b < g.blocks.val.length := by rw [← s.ulen]; exact hu
    have hb : b < f.blocks.val.length := by rw [← s.glen]; exact hg
    have be : blk = u.blocks.val[b] := (Option.some.inj ((List.getElem?_eq_getElem hu).symm.trans hblk)).symm
    subst be
    obtain ⟨⟨-, -, t1⟩, ⟨-, -, t2⟩, -⟩ := s.blocks b hb hg hu
    rw [t2, t1] at htu
    exact (fu b _ (List.getElem?_eq_getElem hb)).2 tuses htu y hy
  | fall _ _ _ _ _ ih => exact ih
  | side _ _ _ _ _ _ ih => exact ih
  | succ _ _ _ _ _ _ ih => exact ih

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- **Liveness passes back over rows that do not define the value.** -/
theorem live_back {fn : ssa.SsaFunction} {b : Nat} {blk : ssa.SsaBlock} (hblk : fn.blocks.val[b]? = some blk)
    {v k0 : Nat} : ∀ j, (∀ i < j, ∃ ins defs, blk.instrs.val[k0 + i]? = some ins ∧
      lower_rt.instr_defs ins newVals = ok defs ∧ v ∉ ids defs.val) →
      LiveAt fn b (k0 + j) v → LiveAt fn b k0 v
  | 0, _, h => h
  | j + 1, rows, h => by
    obtain ⟨ins, defs, hins, hdefs, hv⟩ := rows j (by omega)
    have step : LiveAt fn b (k0 + j) v := LiveAt.fall hblk hins hdefs hv (by rw [Nat.add_assoc]; exact h)
    exact live_back hblk j (fun i hi => rows i (by omega)) step

theorem hc_defs : lower_rt.instr_defs hc newVals = ok newVals := by
  simp [lower_rt.instr_defs, hc]

theorem not_mem_ids_new {v : Nat} : v ∉ ids (newVals).val := by
  simp [ids]

/-- **A live register at a point of `u`'s placement is a live value of `u` there.** -/
theorem progLive_at (s : Setup p slot f g u) {base : Nat}
    (placedU : (u, base) ∈ moduleLayout (replaceFunction p slot u) u.mod_atom.val)
    {ebU : ssa.SsaBlock} (hebU : u.blocks.val.head? = some ebU)
    {b kk : Nat} (hu : b < u.blocks.val.length) (hk : kk ≤ (u.blocks.val[b]).instrs.val.length) {r : Nat}
    (h : BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u)
      ⟨u.mod_atom.val, blockPc u base b + kk⟩ r) :
    ∃ x : ssa.ValId, LiveAt u b kk x.val ∧ r = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot ebU.params.val x := by
  obtain ⟨fn, base', placed, hm, entry, hentry, b', blk', kk', hblk', hk', hpc, x, hlive, hr⟩ := h
  simp only at hm hpc
  have mm : fn.mod_atom.val = u.mod_atom.val := hm.symm
  unfold ModuleFunctionAt at placed
  rw [mm] at placed
  have hpl : (u, base) ∈ placeFunctions ((replaceFunction p slot u).functions.val.filter
      fun f => f.mod_atom.val == u.mod_atom.val) 0 := placedU
  have hpl' : (fn, base') ∈ placeFunctions ((replaceFunction p slot u).functions.val.filter
      fun f => f.mod_atom.val == u.mod_atom.val) 0 := placed
  have hb' : b' < fn.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk').1
  have bz : ∀ (h : ssa.SsaFunction) bs, blockPc h bs 0 = bs := fun h bs => by simp [blockPc]
  have m1 := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := u) (base := base) (Nat.zero_le b)
  have e1 := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := u) (base := base)
    (List.getElem?_eq_getElem hu)
  have m2 := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := fn) (base := base') (Nat.zero_le b')
  have e2 := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := fn) (base := base') hblk'
  rw [bz] at m1 m2
  obtain ⟨rfl, rfl⟩ := placed_unique hpl' hpl (pc := blockPc u base b + kk) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := BeamcProofs.Opt.Extracted.Bsm.blockPc_row_inj (f := fn) (base := base')
    hblk' hk' (List.getElem?_eq_getElem hu) hk (by omega)
  have he : entry = ebU.params.val := by
    rw [hebU] at hentry; simp at hentry; exact hentry.symm
  subst he
  exact ⟨x, hlive, hr⟩

section
variable (s : Setup p slot f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}

/-- The wide row of a site translates in `u` as in `g`. -/
theorem wide_in_u (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    {base : Nat} (placed : ModuleFunctionAt (replaceFunction p slot g) g base)
    {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) {b : Nat} (hb : b < f.blocks.val.length)
    {site : Site} (hs : site ∈ s.sitesAt b) {World : Type} (runtime : Runtime World) :
    instr u base eb.params.val site.i (programLink (funIndex := none) (replaceFunction p slot u)) =
      some (.prim (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).wide) := by
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have f0 := ff.prim (List.getElem?_eq_getElem hb) sok.orig sok.ok
  rw [instr_congr s.sameLayout s.typesAgree base eb.params.val _ site.i f0.below,
    instr_link_congr s.twinProgs.link]
  exact (Classical.choice (site_chainOut s hT ff placed heb hb hs runtime)).wideTranslated

/-- The rows of a site in `u`: padding, and the original at the wide row. -/
theorem pad_rows {b : Nat} (hb : b < f.blocks.val.length) {site : Site} (hs : site ∈ s.sitesAt b)
    (hu : b < u.blocks.val.length) :
    ∀ i < site.len, (u.blocks.val[b]).instrs.val[site.k + i]? =
      some (if i = wideAt site.i site.len then site.i else hc) := by
  intro i hi
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have sok := (s.tri hb hg hu).sites_ok site hs
  rw [sok.padAt i hi, padOf_getElem site.i sok.pos hi]

end

/-- **`liveReads`: the wide row's operands are live at the chain start.** -/
theorem live_reads (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f)
    (total : TransferTotal u) {World : Type} {runtime : Runtime World} (c : ChainSite)
    (hc : chainsOf s hT ff runtime c) :
    ∀ o ∈ c.wide.args, ∀ k, o = .param (k + 1) →
      BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u) ⟨c.m, c.a⟩ k := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro o ho k hk
  simp only [siteChain] at ho ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
  have wu := wide_in_u s hT ff placed heb hb hs runtime
  set w := wideAt site.i site.len with hw
  have wl : w < site.len := wideAt_lt site.i sok.pos
  have rowW := pad_rows s hb hs hu w wl
  rw [if_pos rfl] at rowW
  obtain ⟨⟨uses, huses⟩, -, -⟩ := (total b _ (List.getElem?_eq_getElem hu)).1 site.i (List.mem_of_getElem? rowW)
  have rd := BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.instr_uses_faithful u base eb.params.val _ site.i
    _ uses wu huses o ho
  rcases rd with ⟨x, hx, rfl⟩ | ⟨cst, rfl⟩ | rfl
  · simp only [operand, Operand.param.injEq] at hk
    have kx : k = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot eb.params.val x := by omega
    have l0 : LiveAt u b (site.k + w) x.val := LiveAt.use (List.getElem?_eq_getElem hu) rowW huses
      (by simp [ids]; exact ⟨x, hx, rfl⟩)
    have l1 : LiveAt u b site.k x.val := by
      refine live_back (List.getElem?_eq_getElem hu) w (fun i hi => ?_) l0
      have ri := pad_rows s hb hs hu i (by omega)
      rw [if_neg (by omega)] at ri
      exact ⟨hc, newVals, ri, hc_defs, not_mem_ids_new⟩
    refine ⟨u, base, placedU, ?_, eb.params.val, by simp [hebU, hpar], b, u.blocks.val[b], site.k,
      List.getElem?_eq_getElem hu, by have := sok.fits; simp only [Site.len] at this
                                      rw [s.sameLayout.rows b hg hu]; omega,
      by simp only; rw [s.sameLayout.blockPc base b], x, l1, kx⟩
    simp only; exact (congrArg (·.val) s.twinFns.mod).symm
  · cases hk
  · cases hk

/-- A live value of `u` gives a live register of the program with `u`. -/
theorem progLive_of (s : Setup p slot f g u) {base : Nat}
    (placedU : ModuleFunctionAt (replaceFunction p slot u) u base)
    {eb : ssa.SsaBlock} (heb : g.blocks.val.head? = some eb) {b : Nat} (hu : b < u.blocks.val.length)
    {kk : Nat} (hk : kk ≤ (u.blocks.val[b]).instrs.val.length) {x : ssa.ValId} (l : LiveAt u b kk x.val) :
    BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u)
      ⟨g.mod_atom.val, blockPc g base b + kk⟩ (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot eb.params.val x) := by
  obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
  have hg : b < g.blocks.val.length := by rw [← s.ulen]; exact hu
  refine ⟨u, base, placedU, (congrArg (·.val) s.twinFns.mod).symm, eb.params.val, by simp [hebU, hpar],
    b, u.blocks.val[b], kk, List.getElem?_eq_getElem hu, hk, ?_, x, l, rfl⟩
  simp only; rw [s.sameLayout.blockPc base b]

/-- A live register at a point of the chain's function is not fresh. -/
theorem not_fresh (s : Setup p slot f g u) (fu : FUses f) {e : List ssa.ValId} {n0 : Nat}
    (hn : f.val_types.val.length ≤ n0) {fresh : Nat → Prop}
    (fs : ∀ r, fresh r → ∃ v : ssa.ValId, r = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot e v ∧ n0 ≤ v.val)
    {b kk : Nat} {x : ssa.ValId} (l : LiveAt u b kk x.val) :
    ¬ fresh (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot e x) := by
  intro hf
  obtain ⟨v, hv, le⟩ := fs _ hf
  have := slot_injective e hv
  subst this
  have := live_below s fu l
  omega

theorem site_n0 (s : Setup p slot f g u) {b : Nat} (hb : b < f.blocks.val.length) {site : Site}
    (hs : site ∈ s.sitesAt b) : f.val_types.val.length ≤ site.n0.val := by
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have := s.T_mono b (Nat.le_of_lt hb)
  have := sok.n0
  rw [s.T0] at *
  omega

/-- **`liveExit`.** -/
theorem live_exit (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f) (fu : FUses f)
    (total : TransferTotal u) {World : Type} {runtime : Runtime World} (c : ChainSite)
    (hc : chainsOf s hT ff runtime c) :
    ∀ r, BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u)
        ⟨c.m, c.a + c.rows.length⟩ r →
      ¬ c.fresh r ∧ (r ∈ c.wide.replacements ∨
        BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u) ⟨c.m, c.a⟩ r) := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro r hr
  generalize hco : Classical.choice (site_chainOut s hT ff placed heb hb hs runtime) = co at hr ⊢
  have wu := wide_in_u s hT ff placed heb hb hs runtime
  rw [hco] at wu
  simp only [siteChain] at hr ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have len : co.prows.length = site.len := by rw [co.length, Chains.deref_val]; rfl
  have fits := sok.fits
  have rows := s.sameLayout.rows b hg hu
  simp only [Site.len] at len fits
  obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
  have hpt : blockPc g base b + site.k + co.prows.length = blockPc u base b + (site.k + site.len) := by
    rw [s.sameLayout.blockPc base b, len]; simp only [Site.len]; omega
  rw [hpt, (congrArg (·.val) s.twinFns.mod).symm] at hr
  have pu' : (u, base) ∈ moduleLayout (replaceFunction p slot u) u.mod_atom.val := placedU
  obtain ⟨x, lx, rfl⟩ := progLive_at s pu' hebU hu (by rw [rows]; simp only [Site.len]; omega) hr
  rw [hpar]
  refine ⟨not_fresh s fu (site_n0 s hb hs) co.freshSlots lx, ?_⟩
  set w := wideAt site.i site.len with hw
  have wl : w < site.len := wideAt_lt site.i sok.pos
  have rowW := pad_rows s hb hs hu w wl
  rw [if_pos rfl] at rowW
  obtain ⟨-, ⟨defs, hdefs⟩, -⟩ := (total b _ (List.getElem?_eq_getElem hu)).1 site.i (List.mem_of_getElem? rowW)
  have wr := BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.instr_defs_faithful u base eb.params.val _ site.i
    _ defs wu hdefs
  by_cases xd : x.val ∈ ids defs.val
  · left
    obtain ⟨y, hy, hyx⟩ := mem_ids xd
    have : y = x := Xlate.valId_eq hyx
    subst this
    have hrep : co.wide.replacements = defs.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot eb.params.val) := wr
    rw [hrep]
    exact List.mem_map_of_mem hy
  · right
    have l1 : LiveAt u b site.k x.val := by
      refine live_back (List.getElem?_eq_getElem hu) site.len (fun i hi => ?_) lx
      have ri := pad_rows s hb hs hu i hi
      by_cases e : i = w
      · rw [if_pos e] at ri
        exact ⟨site.i, defs, ri, hdefs, xd⟩
      · rw [if_neg e] at ri
        exact ⟨hc, newVals, ri, hc_defs, not_mem_ids_new⟩
    exact progLive_of s placedU heb hu (by rw [rows]; omega) l1

/-- **`liveFail`.** -/
theorem live_fail (s : Setup p slot f g u) {external : FullMachine.Exports} {TT : FullSsa.Program}
    (hT : program (funIndex := none) (replaceFunction p slot g) external = some TT) (ff : FFacts f) (fu : FUses f)
    (total : TransferTotal u) {World : Type} {runtime : Runtime World} (c : ChainSite) (tg : Nat)
    (hc : chainsOf s hT ff runtime c) (hf : c.wide.failBlock = some tg) :
    ∀ r, BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u) ⟨c.m, tg⟩ r →
      ¬ c.fresh r ∧
        BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u) ⟨c.m, c.a⟩ r := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  intro r hr
  generalize hco : Classical.choice (site_chainOut s hT ff placed heb hb hs runtime) = co at hr hf ⊢
  have wu := wide_in_u s hT ff placed heb hb hs runtime
  rw [hco] at wu
  simp only [siteChain] at hr hf ⊢
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
  have sok := (s.tri hb hg hu).sites_ok site hs
  have rows := s.sameLayout.rows b hg hu
  obtain ⟨ebU, hebU, hpar⟩ := s.uHead heb
  set w := wideAt site.i site.len with hw
  have wl : w < site.len := wideAt_lt site.i sok.pos
  have rowW := pad_rows s hb hs hu w wl
  rw [if_pos rfl] at rowW
  obtain ⟨-, -, ⟨t, ht⟩⟩ := (total b _ (List.getElem?_eq_getElem hu)).1 site.i (List.mem_of_getElem? rowW)
  obtain ⟨ft, tparams⟩ := BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.instr_side_exit_faithful u base
    eb.params.val _ site.i _ t wu ht
  change co.wide.failBlock = _ at ft
  rw [hf] at ft
  cases t with
  | none => cases ft
  | some tb =>
    simp only [Option.map_some, Option.some.injEq] at ft
    obtain ⟨tblk, htblk, hpe⟩ := tparams tb rfl
    have htb : tb.val < u.blocks.val.length := (List.getElem?_eq_some_iff.mp htblk).1
    subst ft
    rw [(congrArg (·.val) s.twinFns.mod).symm] at hr
    have pu' : (u, base) ∈ moduleLayout (replaceFunction p slot u) u.mod_atom.val := placedU
    have hr0 : BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.ProgLive (replaceFunction p slot u)
        ⟨u.mod_atom.val, blockPc u base tb.val + 0⟩ r := by simpa using hr
    obtain ⟨x, lx, rfl⟩ := progLive_at s pu' hebU htb (Nat.zero_le _) hr0
    rw [hpar]
    refine ⟨not_fresh s fu (site_n0 s hb hs) co.freshSlots lx, ?_⟩
    have l0 : LiveAt u b (site.k + w) x.val :=
      LiveAt.side (List.getElem?_eq_getElem hu) rowW ht htblk lx (by rw [hpe]; exact not_mem_ids_new)
    have l1 : LiveAt u b site.k x.val := by
      refine live_back (List.getElem?_eq_getElem hu) w (fun i hi => ?_) l0
      have ri := pad_rows s hb hs hu i (by omega)
      rw [if_neg (by omega)] at ri
      exact ⟨hc, newVals, ri, hc_defs, not_mem_ids_new⟩
    have fits := sok.fits
    simp only [Site.len] at fits
    exact progLive_of s placedU heb hu (by rw [rows]; omega) l1

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Live
