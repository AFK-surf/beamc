/-
`FRAGMENT-DECIDE`, second batch: the bit-syntax flags operand. `validate::flags_ok` accepts a
flag bit set within {2, 4, 16}, `[]`, or a literal that is a proper list of the atoms `little`,
`native`, `signed`, `big`, `unsigned` (`flag_list_ok`, `crates/beamc-core/src/beam/validate.rs`).
Every such operand decodes under the reference front end (`Frontend.bitsFlags`), when the
module's literals are the values `literalValues` gives.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LoaderShapeDecode
import BeamcProofs.Lift.AtomTable

namespace BeamcProofs.Top.Loader

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend
open private bitsFlags bitsFlags.go from BeamcProofs.Frontend.DecodeInstructions

/-- The five flag atoms. -/
def FlagName (nm : String) : Prop :=
  nm = "little" ∨ nm = "native" ∨ nm = "signed" ∨ nm = "big" ∨ nm = "unsigned"

/-- From node `cur`, the term is a proper list of flag atoms. -/
inductive FlagChain (t : etf.EtfTerm) : Nat → Prop
  | nil {cur : Nat} (h : t.nodes.val[cur]? = some .Nil) : FlagChain t cur
  | cons {cur : Nat} {head tail : U32} {nm : String}
      (h : t.nodes.val[cur]? = some (.Cons head tail))
      (hh : t.nodes.val[head.val]? = some (.Atom nm)) (flag : FlagName nm)
      (rest : FlagChain t tail.val) : FlagChain t cur

/-! ### The validator's walk -/

theorem str_eq_true {s : String} {t : Str} {b : Bool} (lit : String)
    (h : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok b)
    (e : beamc_core.utf8Bytes lit = t.val) (hb : b = true) : s = lit := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at h
  have hb' := (Result.ok_injective h).trans hb
  have : beamc_core.utf8Bytes s = beamc_core.utf8Bytes lit := by
    rw [e]; simpa using hb'
  exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj this

theorem node_is_flag_atom_true {t : etf.EtfTerm} {h : U32}
    (ok : beam.validate.node_is_flag_atom t h = ok true) :
    ∃ nm, t.nodes.val[h.val]? = some (.Atom nm) ∧ FlagName nm := by
  unfold beam.validate.node_is_flag_atom at ok
  try simp only [lift, bind_ok] at ok
  split at ok
  · cases Result.ok_injective ok
  · rename_i inRange
    obtain ⟨en, hen, ok⟩ := (bind_ok_iff _ _ _).mp ok
    obtain ⟨hi, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hen
    have hv : (UScalar.cast .Usize h).val = h.val := BeamcProofs.Lift.AtomTable.cast_u32_usize h
    have get : t.nodes.val[h.val]? = some t.nodes.val[(UScalar.cast .Usize h).val] := by
      rw [← hv]; exact List.getElem?_eq_getElem hi
    revert get ok
    generalize t.nodes.val[(UScalar.cast .Usize h).val] = node
    intro ok get
    cases node
    case Atom nm =>
      refine ⟨nm, get, ?_⟩
      obtain ⟨b0, h0, ok⟩ := (bind_ok_iff _ _ _).mp ok
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte] at ok
        obtain ⟨b1, h1, ok⟩ := (bind_ok_iff _ _ _).mp ok
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at ok
          obtain ⟨b2, h2, ok⟩ := (bind_ok_iff _ _ _).mp ok
          cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte] at ok
            obtain ⟨b3, h3, ok⟩ := (bind_ok_iff _ _ _).mp ok
            cases b3
            · simp only [Bool.false_eq_true, ↓reduceIte] at ok
              exact .inr (.inr (.inr (.inr
                (str_eq_true "unsigned" ok (by first | rfl | decide +kernel) rfl))))
            · exact .inr (.inr (.inr (.inl
                (str_eq_true "big" h3 (by first | rfl | decide +kernel) rfl))))
          · exact .inr (.inr (.inl (str_eq_true "signed" h2 (by first | rfl | decide +kernel) rfl)))
        · exact .inr (.inl (str_eq_true "native" h1 (by first | rfl | decide +kernel) rfl))
      · exact .inl (str_eq_true "little" h0 (by first | rfl | decide +kernel) rfl)
    all_goals
      have h2 : false = true := Result.ok_injective ok
      cases h2

/-- A walk that has stopped returns its state. -/
private theorem loop_stopped {v : alloc.vec.Vec etf.EtfNode} {i : U32} {n cur steps : Usize}
    {s r : U8} (hs : s ≠ 0#u8)
    (h : beam.validate.flag_list_ok_loop v i n cur steps s = ok r) : r = s := by
  unfold beam.validate.flag_list_ok_loop at h
  split at h <;> (try split at h) <;>
    first
      | exact (Result.ok_injective h).symm
      | exact absurd ‹s = 0#u8› hs

theorem flag_loop_chain (t : etf.EtfTerm) :
    ∀ (f : Nat) (cur steps : Usize) (r : U8),
      (alloc.vec.Vec.len t.nodes).val - steps.val = f →
      beam.validate.flag_list_ok_loop t.nodes t.root (alloc.vec.Vec.len t.nodes) cur steps
        0#u8 = ok r →
      r = 1#u8 → FlagChain t cur.val := by
  intro f
  induction f with
  | zero =>
    intro cur steps r hf h hr
    unfold beam.validate.flag_list_ok_loop at h
    have : ¬ steps < alloc.vec.Vec.len t.nodes := by
      intro g; have : steps.val < (alloc.vec.Vec.len t.nodes).val := g; omega
    simp only [this, ↓reduceIte] at h
    cases Result.ok_injective h
    cases hr
  | succ f ih =>
    intro cur steps r hf h hr
    unfold beam.validate.flag_list_ok_loop at h
    split at h
    · simp only [↓reduceIte] at h
      split at h
      · cases loop_stopped (by decide) h
        cases hr
      · rename_i inRange
        obtain ⟨en, hen, h⟩ := (bind_ok_iff _ _ _).mp h
        obtain ⟨hi, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hen
        have get : t.nodes.val[cur.val]? = some t.nodes.val[cur.val] :=
          List.getElem?_eq_getElem hi
        revert get
        generalize t.nodes.val[cur.val] = node at h
        intro get
        cases node
        all_goals first
          | (cases loop_stopped (by decide) h; cases hr; done)
          | skip
        · exact .nil get
        · rename_i head tail
          obtain ⟨b, hb, h⟩ := (bind_ok_iff _ _ _).mp h
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases loop_stopped (by decide) h
            cases hr
          · simp only [↓reduceIte, lift, bind_ok] at h
            obtain ⟨s1, hs1, h⟩ := (bind_ok_iff _ _ _).mp h
            have s1v := BeamcProofs.Lift.AtomTable.add_one_val hs1
            have flag := node_is_flag_atom_true (t := ⟨t.nodes, t.root⟩) hb
            obtain ⟨nm, hh, fl⟩ := flag
            have rest := ih _ _ r (by omega) h hr
            rw [BeamcProofs.Lift.AtomTable.cast_u32_usize] at rest
            exact .cons get hh fl rest
    · cases Result.ok_injective h
      cases hr

theorem flag_list_ok_chain {t : etf.EtfTerm}
    (h : beam.validate.flag_list_ok t = ok true) : FlagChain t t.root.val := by
  unfold beam.validate.flag_list_ok at h
  simp only [lift, bind_ok] at h
  obtain ⟨st, hst, h⟩ := (bind_ok_iff _ _ _).mp h
  have e : st = 1#u8 := by
    have := Result.ok_injective h
    simpa using this
  have chain := flag_loop_chain t _ _ 0#usize st rfl hst e
  rwa [BeamcProofs.Lift.AtomTable.cast_u32_usize] at chain

/-! ### The reference decoding -/

theorem chain_go {link : Linkage} {ctx : Context} (hlink : ctx.link = link) {t : etf.EtfTerm}
    {cur : Nat} (hc : FlagChain t cur) :
    ∀ fuel v, etfValue link t fuel cur = some v → (bitsFlags.go ctx v).isSome := by
  induction hc with
  | nil get =>
    intro fuel v hv
    cases fuel with
    | zero => simp [etfValue] at hv
    | succ fuel =>
      simp [etfValue, get] at hv
      subst hv
      simp [bitsFlags.go]
  | cons get hh flag rest ih =>
    rename_i cur head tail nm
    intro fuel v hv
    cases fuel with
    | zero => simp [etfValue] at hv
    | succ fuel =>
      simp only [etfValue, get, Option.bind_eq_bind, Option.bind_some] at hv
      obtain ⟨vh, hvh, vt, hvt, rfl⟩ : ∃ vh, etfValue link t fuel head.val = some vh ∧
          ∃ vt, etfValue link t fuel tail.val = some vt ∧ v = .cons vh vt := by
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
        obtain ⟨vh, hvh, vt, hvt, e⟩ := hv
        exact ⟨vh, hvh, vt, hvt, e.symm⟩
      have tailSome := ih fuel vt hvt
      cases fuel with
      | zero => simp [etfValue] at hvh
      | succ fuel =>
        simp only [etfValue, hh, Option.bind_eq_bind, Option.bind_some] at hvh
        obtain ⟨idx, hidx, rfl⟩ : ∃ idx, link.names.idxOf? nm = some idx ∧ vh = .atom idx := by
          simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hvh
          obtain ⟨idx, hidx, e⟩ := hvh
          exact ⟨idx, hidx, e.symm⟩
        obtain ⟨hi, hn, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        have named : ctx.link.names[idx]? = some nm := by
          rw [hlink, List.getElem?_eq_getElem hi, hn]
        obtain ⟨⟨e, s⟩, hes⟩ := Option.isSome_iff_exists.mp tailSome
        rcases flag with rfl | rfl | rfl | rfl | rfl <;>
          simp [bitsFlags.go, hes, named]

/-! ### `flags_ok` -/

theorem literalValues_get {link : Linkage} :
    ∀ (entries : List (alloc.vec.Vec U8)) (values : List (Option FullVal)),
      literalValues link entries = ok values →
      ∀ (i : Nat) (hi : i < entries.length) (t : etf.EtfTerm),
        etf.decode_etf entries[i].slice = ok (.Ok t) →
        values[i]? = some (etfValue link t t.nodes.length t.root.val)
  | [], _, _, i, hi, _, _ => absurd hi (by simp)
  | entry :: rest, values, h, i, hi, t, ht => by
    unfold literalValues at h
    obtain ⟨decoded, hd, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨tail, htail, h⟩ := (bind_ok_iff _ _ _).mp h
    cases Result.ok_injective h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      rw [ht] at hd
      cases Result.ok_injective hd
      simp
    | succ i =>
      simp only [List.getElem_cons_succ] at ht
      simpa using literalValues_get rest tail htail i (by simpa using hi) t ht

theorem flags_some {link : Linkage} {m : BeamModule} {literals : List (Option FullVal)}
    {ctx : Context} (hctx : moduleContext link m literals = some ctx)
    (hvals : literalValues link m.literals.val = ok literals)
    (litSome : ∀ x ∈ literals, x.isSome) {a : BeamArg}
    (h : beam.validate.flags_ok m a = ok true) : (bitsFlags ctx a).isSome := by
  obtain ⟨hlink, hm, hlit, _⟩ := context_eq hctx
  cases a
  all_goals first
    | (simp [beam.validate.flags_ok] at h; done)
    | skip
  · -- `LiteralRef`
    rename_i l
    simp only [beam.validate.flags_ok, beam.validate.literal_flags_ok, lift, bind_ok] at h
    split at h
    · cases Result.ok_injective h
    · rename_i inRange
      obtain ⟨entry, he, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨hi, rfl⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok he
      obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
      cases r with
      | Err _ => cases Result.ok_injective h
      | Ok t =>
        have chain := flag_list_ok_chain h
        have hlv : (UScalar.cast .Usize l).val = l.val := BeamcProofs.Lift.AtomTable.cast_u32_usize l
        have hi' : l.val < m.literals.val.length := by rw [← hlv]; exact hi
        have hr' : etf.decode_etf m.literals.val[l.val].slice = ok (.Ok t) := by
          rw [← deref_eq_slice]
          have e : m.literals.val[(UScalar.cast .Usize l).val] = m.literals.val[l.val] := by
            simp [hlv]
          rw [← e]; exact hr
        have got := literalValues_get _ literals hvals l.val hi' t hr'
        have someV := litSome _ (List.mem_of_getElem? got)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp someV
        have go := chain_go hlink chain _ v hv
        unfold bitsFlags
        simpa [hlit, got, hv] using go
  · -- `Unsigned`
    rename_i f
    simp only [beam.validate.flags_ok, lift, bind_ok] at h
    have e : f &&& 22#u64 = f := by simpa using Result.ok_injective h
    have ev : f.val &&& 22 = f.val := by
      have := congrArg UScalar.val e
      simpa using this
    simp [bitsFlags, ev]
  · -- `Nil`
    simp [bitsFlags]

end BeamcProofs.Top.Loader
