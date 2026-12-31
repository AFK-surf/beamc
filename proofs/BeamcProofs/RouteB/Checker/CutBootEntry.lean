import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.Opt.Extracted.CoreToFullSsaLiterals
import BeamcProofs.CertCheck.BootShape
import BeamcProofs.Opt.FullPassSound.Gvn.EntryCalls
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierGraph

/-!
# Rule 12: the entry's static facts from the checks that build them (BOOT-ENTRY-PREMISES, G7)

`CutBoot.bootAt_cut_ctx` names `EntryAbiCtx X mabi`: the entry block's parameters, their
distinctness, `cut_abi`'s argument locations, unique definitions and the link's literals being
terms. This file derives each field from what the compiler runs, leaving the identities that
say *which* function, ABI and link the composition put into `X`, and one size bound (`fits`):

* `block0`, `nodup`, `unique` — from `verify_code` (`VerifiedFacts X.f`) given the instruction bound
  `fits` (`verified_entry`, `verified_entry_nodup`, `verified_unique_destinations`);
* `locs`, `locsLen` — from `cut_abi` (`argLocsCut_of_cut_abi`, `CutArgLoc.cut_abi_arg_locs`);
* `litTerms` — every literal of a program link is a term (`programLink_literal_termShape`).

Premises left (the composition supplies them, CUT-SELHOP / BOOT-FCLINK, LV): `hentry` (`X.entry` is
the entry block's parameter list), `hn` (`cut_abi` was called with `|X.entry|` parameters), `harch`
(the arch's argument registers are the target's), `hlit` (`X.link`'s literals are the program
link's), `cut_abi`'s own acceptance with `cut_args_fit` (`hfit`), and `fits` (`X.f`'s instruction
count is `< 2^32`; not given by `verify_code`; it is the bound
`FactReadScope.IndexBounds.instructions` states for every function of the program, the whole-program
premise the optimizer's fact checks already take).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CutBootEntry

open BeamcCore.Opt
open BeamcProofs.Spec
open BeamcProofs.Spec.FullVal (TermShape)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (literalNodeSpec programLink programLink_literal_slot literalTable literalTable_size
   FunIndexTable programLink_literal_table)

/-! ## Every literal of a program link is a term -/

theorem mapM_forall {α β : Type} {f : α → Option β} {P : β → Prop}
    (hf : ∀ a b, f a = some b → P b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ b ∈ l', P b
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    intro b hb; cases hb
  | a :: rest, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hs : rest.mapM f with
      | none => simp [ha, hs] at h
      | some bs =>
        simp only [ha, hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf a _ ha
        · exact mapM_forall hf hs x hx

/-- **One literal node is a term** when every slot it may read is. -/
theorem literalNodeSpec_termShape
    {earlier : Array (Option FullVal)}
    (hk : ∀ (j : Nat) (x : FullVal), earlier[j]?.join = some x → TermShape x)
    {node : ssa.LitNode} {v : FullVal} (h : literalNodeSpec earlier node = some v) :
    TermShape v := by
  have child : ∀ (id : U32) (x : FullVal), earlier[id.val]?.join = some x → TermShape x :=
    fun id x hx => hk id.val x hx
  cases node with
  | Small n =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h; exact .int _
  | BigInt negative bytes =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h; exact .int _
  | Atom id =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h; exact .atom _
  | Nil =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | FloatBits bits =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h; exact .floatBits _
  | Tuple ids =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨es, hes, rfl⟩ := h
    exact .tuple (mapM_forall child hes)
  | Cons head tail =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨hd, hhd, tl, htl, rfl⟩ := h
    exact .cons (child _ _ hhd) (child _ _ htl)
  | Binary bytes size =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    exact .bitstring _
  | Map keys values =>
    simp only [literalNodeSpec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨ps, hps, rfl⟩ := h
      have hpair : ∀ p ∈ ps, TermShape p.1 ∧ TermShape p.2 := by
        refine mapM_forall (fun kv q hq => ?_) hps
        obtain ⟨key, value⟩ := kv
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq] at hq
        obtain ⟨a, ha, b, hb, rfl⟩ := hq
        exact ⟨child _ _ ha, child _ _ hb⟩
      exact .map (fun e he => (hpair e (BeamcProofs.CertCheck.BootShape.mem_canonPairs he)).1)
        (fun e he => (hpair e (BeamcProofs.CertCheck.BootShape.mem_canonPairs he)).2)
  | ExternalFun m n arity =>
    simp only [literalNodeSpec, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .fn (fun _ hx => by cases hx)
  | NativeRecord m n _ names values =>
    simp only [literalNodeSpec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fields, hfields, rfl⟩ := h
      refine .record (mapM_forall (fun kv q hq => ?_) hfields)
      obtain ⟨fieldId, value⟩ := kv
      simp only [Option.bind_eq_some_iff,
        Option.some.injEq] at hq
      obtain ⟨a, ha, rfl⟩ := hq
      exact child _ _ ha

/-- **Every literal of a program link is a term** (`EnvTyped`'s literal half, `boot_run`'s
`hlitT`): node `i` reads only slots `j < i`, which are terms by induction. -/
theorem programLink_literal_termShape (p : ssa.SsaProgram) (t : Option FunIndexTable) :
    ∀ (i : Nat) (v : FullVal), (programLink p t).literal i = some v → TermShape v := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih v hv
  · 
    rw [programLink_literal_table] at hv
    cases hnode : p.literals.val[i]? with
    | none =>
      exfalso
      have hge : p.literals.val.length ≤ i := List.getElem?_eq_none_iff.mp hnode
      simp only [programLink, Option.join_eq_some_iff] at hv
      have : (literalTable p).size ≤ i := by rw [literalTable_size]; exact hge
      rw [Array.getElem?_eq_none this] at hv
      cases hv
    | some node =>
      obtain ⟨pre, hsize, hagree, hslot⟩ := programLink_literal_slot hnode
      rw [hslot] at hv
      refine literalNodeSpec_termShape (fun j x hx => ?_) hv
      have hj : j < i := by
        rw [← hsize]
        by_contra hge
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx
      rw [hagree j hj, ← programLink_literal_table p t] at hx
      exact ih j hj x hx

/-! ## `EntryAbiCtx` from the checks -/

variable {World : Type}

/-- **The entry's static facts from `verify_code`, `cut_abi` and the program link.** -/
theorem entryAbiCtx_of {X : CutCtx World} {target : BeamcCore.Opt.Target}
    {names : Slice String} {fs : Std.U32} {nparams : Std.Usize} {mask : Std.U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {p : ssa.SsaProgram} {t : Option FunIndexTable}
    (ver : BeamcProofs.Opt.Preserve.VerifiedFacts X.f)
    (fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount X.f.blocks.val < 2 ^ 32)
    (hentry : ∀ b0, X.f.blocks.val.head? = some b0 → b0.params.val = X.entry)
    (habi : BeamcCore.CertCheck.certcheck_mach.path_check.cut_abi_lits target names fs nparams mask lts =
      ok X.abi)
    (hn : X.entry.length = nparams.val)
    (hfit : nparams.val ≤ (BeamcProofs.CertCheck.CutArgLoc.regArgs target).length + 16)
    (harch : X.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs target)
    (hlit : X.link.literal = (programLink p t).literal) (raw : BeamcProofs.SsaSym.Ext.RawFlow X.f) :
    EntryAbiCtx X BeamcProofs.Sim.F0.AbiWitness.abiReal := by
  obtain ⟨b0, hh, -⟩ := BeamcProofs.Opt.FullPassSound.Gvn.verified_entry ver
  have hps := hentry b0 hh
  refine ⟨⟨b0, ?_, hps⟩, ?_, argLocsCut_of_cut_abi habi hn hfit harch, ?_, ?_, ?_, ?_⟩
  · cases hb : X.f.blocks.val with
    | nil => rw [hb] at hh; cases hh
    | cons a l =>
      rw [hb] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp
  · rw [← hps]
    exact List.Nodup.map (fun a b h => UScalar.eq_of_val_eq h)
      (BeamcProofs.Opt.FullPassSound.Gvn.verified_entry_nodup ver fits hh)
  · rw [(BeamcProofs.CertCheck.CutArgLoc.cut_abi_arg_locs habi hfit).1, hn]
  · exact BeamcProofs.Opt.FullPassSound.Gvn.verified_unique_destinations ver fits
  · intro p' hp'
    rw [← hps] at hp'
    exact raw.entry b0 (by rw [← List.head?_eq_getElem?]; exact hh) p' hp'
  · intro n x hx
    rw [hlit] at hx
    exact programLink_literal_termShape p t n x hx

end BeamcProofs.RouteB.Checker.CutBootEntry
