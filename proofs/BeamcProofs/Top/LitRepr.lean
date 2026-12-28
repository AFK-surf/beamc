import BeamcProofs.Sim.FullRepr
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcCore.Verify.Types

/-!
# LIT-VALUE-FROM-VERIFY (1), the value half: checked literal objects represent their values

The pure half of `litWordRepr_of_view` (`Top/LitValue.lean`). It knows nothing of the extracted
checker: it takes what `encode.verify.lits.check` establishes, restated over plain lists
(`ObjOK`: the object of every bound literal, at its place, has the layout of its `LitNode`; a
child slot holds the child's immediate or a reference to the child's own place), and the loaded
areas (`Loaded`: the memory holds each decoded word at its area's base address, a reference as
its area's base plus its offset). From these, by strong induction on the literal index (a node's
children come before it in `CoreToFullSsa.literalTable`), every bound literal whose reachable
nodes are covered (`LitKindsCovered`) is represented by its place's address (`repr_of_objOK`).
-/

namespace BeamcProofs.Top.LitValue

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- `CoreToFullSsa.literalNode` (private there), restated: `literalTable_eq` checks by `rfl` that
the table is built with exactly this function. -/
def litNodeVal (earlier : Array (Option FullVal)) :
    ssa.LitNode → Option FullVal :=
  let child := fun id : U32 => earlier[id.val]?.join
  fun node => do
    match node with
    | .Small n => return .int n.val
    | .BigInt negative bytes =>
      let magnitude : Nat := bytes.val.foldr (fun byte total => total * 256 + byte.val) 0
      let value : Int := magnitude
      return .int (if negative then -value else value)
    | .Atom id => return .atom id.val
    | .Nil => return .nil
    | .FloatBits bits => return .floatBits (UInt64.ofNat bits.val)
    | .Tuple ids => return .tuple (← ids.val.mapM child)
    | .Cons head tail => return .cons (← child head) (← child tail)
    | .Binary bytes size =>
      let bits := BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)
      return .bitstring (← bits.extract 0 size.val)
    | .Map keys values =>
      if keys.val.length ≠ values.val.length then none else
      return .map (FullVal.canonPairs (← (keys.val.zip values.val).mapM fun (key, value) => do
        return (← child key, ← child value)))
    | .ExternalFun m n arity => return .fn (.exported m.val n.val arity.val) []
    | .NativeRecord m n exported names values =>
      if names.val.length ≠ values.val.length then
        none
      else
        let fields ← (names.val.zip values.val).mapM fun (fieldId, value) => do
          return (fieldId.val, ← child value)
        let visibility := if exported then RecordVisibility.exportedFields else .privateFields
        return .record m.val n.val visibility fields

theorem literalTable_eq (p : ssa.SsaProgram) : literalTable p =
    p.literals.val.foldl (fun values node => values.push (litNodeVal values node)) #[] :=
  rfl

/-! ## The literal kinds (1) covers -/

/-- A literal node's child indices: a tuple's elements, a cons's head and tail, a map's keys and
values, a record's values. -/
def litChildren : BeamcCore.Opt.ssa.LitNode → List Nat
  | .Tuple ids => ids.val.map (·.val)
  | .Cons h t => [h.val, t.val]
  | .Map ks vs => ks.val.map (·.val) ++ vs.val.map (·.val)
  | .NativeRecord _ _ _ _ vs => vs.val.map (·.val)
  | _ => []

/-- `LitReach p n k`: node `k` of the literal arena is reachable from node `n` through
`litChildren`. -/
inductive LitReach (p : BeamcCore.Opt.ssa.SsaProgram) : Nat → Nat → Prop where
  | refl (n : Nat) : LitReach p n n
  | child {n c k : Nat} {node : BeamcCore.Opt.ssa.LitNode} :
      p.literals.val[n]? = some node → c ∈ litChildren node → LitReach p c k → LitReach p n k

/-- The literal kinds (1) covers, **for literal `n`** (lead's P0 12-18 14:08: per literal, not the
whole arena): an exported fun is covered when its arity is below 256 (`FullRepr.exportFun`,
LIT-VALUE-KINDS-EXPORT-FUN); no node reachable from `n` is a native record (V5 P0-1:
`FullRepr` has no constructor for it; OPEN `LIT-VALUE-KINDS-NATIVE-RECORD`). A map is covered (LIT-VALUE-KINDS, lead 12-20 09:49): its object is
`FullRepr.flatMap`'s layout, its value `canonPairs` of its pairs on both sides, and its keys are
distinct (`MapKeysDistinct`, from `check_narrow`'s `map_keys_distinct`). -/
def LitKindsCovered (p : BeamcCore.Opt.ssa.SsaProgram) (n : Nat) : Prop :=
  ∀ k node, LitReach p n k → p.literals.val[k]? = some node → match node with
    | .ExternalFun _ _ a => a.val < 256
    | .NativeRecord .. => False
    | _ => True

/-- Every map literal's keys, in the literal's own order, have pairwise distinct values
(`FullRepr.flatMap`'s `ks.Nodup`): what `check_narrow`'s `map_keys_distinct` gives
(`LiteralMapKeys.literal_map_pool_keys_nodup_of_narrow`). -/
def MapKeysDistinct (p : BeamcCore.Opt.ssa.SsaProgram) : Prop :=
  ∀ (j : Nat) (keys values : alloc.vec.Vec Std.U32), p.literals.val[j]? = some (BeamcCore.Opt.ssa.LitNode.Map keys values) →
    ∀ ks : List FullVal, List.Forall₂ (fun (id : Std.U32) v => (literalTable p)[id.val]? = some (some v))
      keys.val ks → ks.Nodup

theorem LitKindsCovered.child {p : BeamcCore.Opt.ssa.SsaProgram} {n c : Nat}
    {node : BeamcCore.Opt.ssa.LitNode} (h : LitKindsCovered p n)
    (hn : p.literals.val[n]? = some node) (hc : c ∈ litChildren node) : LitKindsCovered p c :=
  fun k nd r hk => h k nd (.child hn hc r) hk

/-! ## The literal table: a node's value from its children's -/

/-- `literalTable` entry `j` is `literalNode` of node `j` over an array agreeing with the table
below `j` and empty from `j` on. -/
theorem literalTable_at (p : ssa.SsaProgram) {j : Nat} {node : ssa.LitNode}
    (hj : p.literals.val[j]? = some node) :
    ∃ E : Array (Option FullVal), (∀ c, E[c]? = if c < j then (literalTable p)[c]? else none) ∧
      (literalTable p)[j]? = some (litNodeVal E node) := by
  let F := fun (es : Array (Option FullVal)) (nd : ssa.LitNode) => es.push (litNodeVal es nd)
  have key : ∀ (nodes : List ssa.LitNode) (acc : Array (Option FullVal)),
      (∀ i, i < acc.size → (nodes.foldl F acc)[i]? = acc[i]?) ∧
      (∀ k nd, nodes[k]? = some nd → ∃ E : Array (Option FullVal),
        (∀ c, E[c]? = if c < acc.size + k then (nodes.foldl F acc)[c]? else none) ∧
        (nodes.foldl F acc)[acc.size + k]? = some (litNodeVal E nd)) := by
    intro nodes
    induction nodes with
    | nil => intro acc; exact ⟨fun _ _ => rfl, fun k nd h => by simp at h⟩
    | cons x rest ih =>
      intro acc
      obtain ⟨ih1, ih2⟩ := ih (F acc x)
      have hsz : (F acc x).size = acc.size + 1 := by simp [F]
      refine ⟨fun i hi => ?_, fun k nd hk => ?_⟩
      · rw [List.foldl_cons, ih1 i (by omega)]
        simp only [F]
        rw [Array.getElem?_push]
        simp [show i ≠ acc.size by omega]
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          refine ⟨acc, fun c => ?_, ?_⟩
          · split
            · rename_i hc
              rw [List.foldl_cons, ih1 c (by omega)]
              simp only [F]
              rw [Array.getElem?_push]
              simp [show c ≠ acc.size by omega]
            · rename_i hc
              simp only [Nat.add_zero] at hc
              exact Array.getElem?_eq_none (by omega)
          · rw [List.foldl_cons, Nat.add_zero, ih1 acc.size (by omega)]
            simp [F]
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨E, hE, hv⟩ := ih2 k nd hk
          refine ⟨E, fun c => ?_, ?_⟩
          · rw [hE c, hsz, List.foldl_cons]
            simp only [show acc.size + 1 + k = acc.size + (k + 1) by omega]
          · rw [List.foldl_cons, show acc.size + (k + 1) = (F acc x).size + k by omega]
            exact hv
  obtain ⟨-, k2⟩ := key p.literals.val #[]
  obtain ⟨E, hE, hv⟩ := k2 j node hj
  exact ⟨E, by simpa [literalTable_eq] using hE, by simpa [literalTable_eq] using hv⟩

/-- A child read through such an array is an earlier entry of the table. -/
theorem earlier_child {p : ssa.SsaProgram} {j : Nat} {E : Array (Option FullVal)}
    (hE : ∀ c, E[c]? = if c < j then (literalTable p)[c]? else none) {c : Nat} {v : FullVal}
    (h : E[c]?.join = some v) : c < j ∧ (literalTable p)[c]? = some (some v) := by
  rw [hE c] at h
  split at h
  · exact ⟨by assumption, by simpa [Option.join_eq_some_iff] using h⟩
  · simp at h

theorem mapM_forall₂ {α β} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → List.Forall₂ (fun a b => f a = some b) l vs
  | [], vs, h => by simp at h; subst h; exact .nil
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_forall₂ hbs)

/-! ## The checked layout, over plain lists -/

/-- Word `k` of the object at place `pl` (`lits.rs` `word_at`: the area word `offset / 8 + k`;
the offset's tag bits do not move the index). -/
def wordAt (ro : List Std.U64) (st : List encode.verify.lits.Word) (pl : encode.verify.lits.Place)
    (k : Nat) : Option encode.verify.lits.Word :=
  if pl.readonly then (ro[pl.offset.val / 8 + k]?).map .Imm else st[pl.offset.val / 8 + k]?

/-- Word `k` of the object at `pl` is the immediate `v`. -/
def ImmAt (ro : List Std.U64) (st : List encode.verify.lits.Word) (pl : encode.verify.lits.Place)
    (k v : Nat) : Prop :=
  ∃ w : Std.U64, wordAt ro st pl k = some (.Imm w) ∧ w.val = v

/-- The immediate word of an immediate literal (`lits.rs` `immediate`): a fixnum, an atom, `[]`. -/
def immNat : ssa.LitNode → Option Nat
  | .Small v => if fixMin ≤ v.val ∧ v.val ≤ fixMax then some (encodeSmall v.val).toNat else none
  | .Atom x => some (encodeAtom x.val).toNat
  | .Nil => some termNil.toNat
  | _ => none

/-- Slot `k` of the object at `ap` holds literal `c`: its immediate, or a reference to `c`'s
place (`lits.rs` `slot` + `bind`). -/
def SlotOK (lits : List ssa.LitNode) (ro : List Std.U64) (st : List encode.verify.lits.Word)
    (pl : Nat → Option encode.verify.lits.Place) (ap : encode.verify.lits.Place) (k c : Nat) : Prop :=
  ∃ node, lits[c]? = some node ∧
    match immNat node with
    | some v => ImmAt ro st ap k v
    | none => ∃ q, wordAt ro st ap k = some (.Ref q) ∧ pl c = some q

/-- The little-endian value of bytes. -/
def leNat : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leNat bs

/-- Word `l` of a byte string (`lits.rs` `le_word`: bytes `8 l .. 8 l + 7`, zero-padded). -/
def leWordOf (bytes : List Std.U8) (l : Nat) : Nat :=
  leNat (((bytes.drop (8 * l)).take 8).map (·.val))

/-- The words of `bytes` from word `k` on (`lits.rs` `bytes_words`). -/
def BytesAt (ro : List Std.U64) (st : List encode.verify.lits.Word) (ap : encode.verify.lits.Place)
    (k : Nat) (bytes : List Std.U8) : Prop :=
  ∀ l, l < (bytes.length + 7) / 8 → ImmAt ro st ap (k + l) (leWordOf bytes l)

/-- A bignum magnitude outside the fixnum range for its sign (`lits.rs` `big_not_small`). -/
def BigNotSmall (negative : Bool) (m : Nat) : Prop :=
  if negative then 2 ^ 59 < m else 2 ^ 59 ≤ m

/-- The object of a literal `node` at `ap` (`lits.rs` `object`, the kinds (1) covers; the others
are not constrained here). -/
def ObjOK (lits : List ssa.LitNode) (ro : List Std.U64) (st : List encode.verify.lits.Word)
    (pl : Nat → Option encode.verify.lits.Place) (ap : encode.verify.lits.Place) :
    ssa.LitNode → Prop
  | .Cons hd tl => ap.offset.val % 8 = 1 ∧ SlotOK lits ro st pl ap 0 hd.val ∧
      SlotOK lits ro st pl ap 1 tl.val
  | .FloatBits b => ap.offset.val % 8 = 2 ∧ ImmAt ro st ap 0 (makeHeader hdrFloat 1).toNat ∧
      ImmAt ro st ap 1 b.val
  | .BigInt neg mag => ap.offset.val % 8 = 2 ∧ BigNotSmall neg (leNat (mag.val.map (·.val))) ∧
      ImmAt ro st ap 0 (makeHeader (if neg then hdrBignumNeg else hdrBignumPos)
        ((mag.val.length + 7) / 8)).toNat ∧
      BytesAt ro st ap 1 mag.val
  | .Binary bytes bs => ap.offset.val % 8 = 2 ∧
      ImmAt ro st ap 0 (makeHeader hdrHeapBin (1 + (bytes.val.length + 7) / 8)).toNat ∧
      ImmAt ro st ap 1 bs.val ∧ BytesAt ro st ap 2 bytes.val
  | .Tuple es => ap.offset.val % 8 = 2 ∧ ImmAt ro st ap 0 (makeHeader hdrTuple es.val.length).toNat ∧
      ∀ k (c : Std.U32), es.val[k]? = some c → SlotOK lits ro st pl ap (1 + k) c.val
  | .Map ks vs => ap.offset.val % 8 = 2 ∧ ks.val.length = vs.val.length ∧
      ImmAt ro st ap 0 (makeHeader hdrMap (1 + 2 * ks.val.length)).toNat ∧
      (ks.val.length < 2 ^ 56 → ImmAt ro st ap 1 (encodeSmall ((4 * ks.val.length : Nat) : Int)).toNat) ∧
      (∀ k (c : Std.U32), ks.val[k]? = some c → SlotOK lits ro st pl ap (1 + (1 + k)) c.val) ∧
      (∀ k (c : Std.U32), vs.val[k]? = some c →
        SlotOK lits ro st pl ap (1 + (1 + ks.val.length + k)) c.val)
  | .ExternalFun m f a => ap.offset.val % 8 = 2 ∧
      ImmAt ro st ap 0 (makeHeader hdrExport 3).toNat ∧
      ImmAt ro st ap 1 (encodeAtom m.val).toNat ∧
      ImmAt ro st ap 2 (encodeAtom f.val).toNat ∧
      ImmAt ro st ap 3 (encodeSmall a.val).toNat
  | .NativeRecord .. => True
  | _ => False

/-! ## The loaded areas -/

/-- The loaded value of a decoded word, with `A b` the final address of the read-only (`b`) or
the storage area. -/
def loadW (A : Bool → Nat) : encode.verify.lits.Word → Nat
  | .Imm w => w.val
  | .Ref q => A q.readonly + q.offset.val

/-- The address a place denotes (the tag included). -/
def addrOf (A : Bool → Nat) (q : encode.verify.lits.Place) : Nat := A q.readonly + q.offset.val

/-- The heap view holds both decoded areas at `A true` / `A false` (what `LitAreaLoaded` and
`sees` give, with the area sizes `decode_areas` bounds). -/
structure Loaded (h : HeapView) (ro : List Std.U64) (st : List encode.verify.lits.Word)
    (A : Bool → Nat) : Prop where
  ro_mem : ∀ i (w : Std.U64), ro[i]? = some w → h.stable (A true + 8 * i) = some (UInt64.ofNat w.val)
  st_mem : ∀ i x, st[i]? = some x → loadW A x < 2 ^ 64 ∧
    h.stable (A false + 8 * i) = some (UInt64.ofNat (loadW A x))
  ro_al : ro ≠ [] → A true % 8 = 0 ∧ A true + 8 * ro.length ≤ 2 ^ 64
  st_al : st ≠ [] → A false % 8 = 0 ∧ A false + 8 * st.length ≤ 2 ^ 64
  ro_len : ro.length < 2 ^ 29
  st_len : st.length < 2 ^ 29
  /-- Both areas lie in the program's constant area, where a flat map need not be sorted. -/
  ro_lit : ∀ i (w : Std.U64), ro[i]? = some w → (h.consts (A true + 8 * i)).isSome
  st_lit : ∀ i x, st[i]? = some x → (h.consts (A false + 8 * i)).isSome

/-- A word the layout reads lies in the constant area. -/
theorem Loaded.lit {h : HeapView} {ro st A} (L : Loaded h ro st A) {ap : encode.verify.lits.Place}
    {k : Nat} {x : encode.verify.lits.Word} (hx : wordAt ro st ap k = some x) :
    (h.consts (A ap.readonly + 8 * (ap.offset.val / 8 + k))).isSome := by
  unfold wordAt at hx
  split at hx
  · rename_i hr
    obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hx
    rw [hr]; exact L.ro_lit _ w hw
  · rename_i hr
    simp only [Bool.not_eq_true] at hr
    rw [hr]; exact L.st_lit _ x hx

/-- A word the layout reads is in memory at its address, which is in range. -/
theorem Loaded.word {h : HeapView} {ro st A} (L : Loaded h ro st A) {ap : encode.verify.lits.Place}
    {k : Nat} {x : encode.verify.lits.Word} (hx : wordAt ro st ap k = some x) :
    h.stable (A ap.readonly + 8 * (ap.offset.val / 8 + k)) = some (UInt64.ofNat (loadW A x)) ∧
    loadW A x < 2 ^ 64 ∧ A ap.readonly % 8 = 0 ∧
    A ap.readonly + 8 * (ap.offset.val / 8 + k) + 8 ≤ 2 ^ 64 ∧ ap.offset.val / 8 + k < 2 ^ 29 := by
  unfold wordAt at hx
  split at hx
  · rename_i hr
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    have ne : ro ≠ [] := by intro e; simp [e] at hlt
    obtain ⟨a8, ab⟩ := L.ro_al ne
    have := L.ro_len
    rw [hr]
    refine ⟨L.ro_mem _ w hw, w.hBounds, a8, by omega, by omega⟩
  · rename_i hr
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    have ne : st ≠ [] := by intro e; simp [e] at hlt
    obtain ⟨a8, ab⟩ := L.st_al ne
    have := L.st_len
    obtain ⟨lt, hm⟩ := L.st_mem _ x hx
    simp only [Bool.not_eq_true] at hr
    rw [hr]
    exact ⟨hm, lt, a8, by omega, by omega⟩

/-- The address of an object's word `k` (`p` the untagged base). -/
theorem base_eq (A : Nat) (off k : Nat) : A + 8 * (off / 8 + k) = (A + (off - off % 8)) + 8 * k := by
  have := Nat.div_add_mod off 8
  omega

/-! ## Immediates -/

theorem immNat_repr {p : ssa.SsaProgram} {h : HeapView} {c : Nat} {node : ssa.LitNode}
    {iv : Nat} {v : FullVal} (hn : p.literals.val[c]? = some node) (hi : immNat node = some iv)
    (hv : (literalTable p)[c]? = some (some v)) : FullRepr h (BitVec.ofNat 64 iv) v := by
  obtain ⟨E, -, hl⟩ := literalTable_at p hn
  rw [hv] at hl
  cases node with
  | Small x =>
    simp only [immNat] at hi
    split at hi
    · rename_i fx
      cases hi
      simp only [litNodeVal, Option.some.injEq] at hl
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hl
      subst hl
      exact fullRepr_small fx
    · cases hi
  | Atom x =>
    simp only [immNat, Option.some.injEq] at hi
    subst hi
    simp only [litNodeVal, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hl
    subst hl
    exact fullRepr_atom x.hBounds
  | Nil =>
    simp only [immNat, Option.some.injEq] at hi
    subst hi
    simp only [litNodeVal, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hl
    subst hl
    exact fullRepr_nil
  | _ => simp [immNat] at hi


/-! ## Bytes as words -/

theorem leNat_append : ∀ (xs ys : List Nat), leNat (xs ++ ys) = leNat xs + 256 ^ xs.length * leNat ys
  | [], ys => by simp [leNat]
  | x :: xs, ys => by
    simp only [List.cons_append, leNat, leNat_append xs ys, List.length_cons, Nat.pow_succ]
    ring

theorem leNat_lt : ∀ (xs : List Nat), (∀ b ∈ xs, b < 256) → leNat xs < 256 ^ xs.length
  | [], _ => by simp [leNat]
  | x :: xs, h => by
    have hx := h x (by simp)
    have := leNat_lt xs (fun b hb => h b (by simp [hb]))
    simp only [leNat, List.length_cons, Nat.pow_succ]
    nlinarith

/-- Byte `i` of a little-endian value. -/
theorem leNat_byte : ∀ (xs : List Nat), (∀ b ∈ xs, b < 256) → ∀ i,
    leNat xs / 256 ^ i % 256 = xs.getD i 0
  | [], _, i => by simp [leNat]
  | x :: xs, h, 0 => by
    have hx := h x (by simp)
    simp only [leNat, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | x :: xs, h, i + 1 => by
    have hx := h x (by simp)
    have ih := leNat_byte xs (fun b hb => h b (by simp [hb])) i
    simp only [leNat, List.getD_cons_succ, Nat.pow_succ]
    rw [← ih, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
    congr 2
    omega

/-- The foldr magnitude `literalNode` reads is the little-endian value. -/
theorem foldr_mag : ∀ (bs : List Std.U8),
    bs.foldr (fun byte total => total * 256 + byte.val) 0 = leNat (bs.map (·.val))
  | [] => rfl
  | b :: bs => by simp only [List.foldr_cons, foldr_mag bs, List.map_cons, leNat]; ring

/-- The words of a byte list (`lits.rs` `bytes_words` / the encoder's `le_word`s). -/
def chunks (bs : List Nat) : List UInt64 :=
  (List.range ((bs.length + 7) / 8)).map fun l => UInt64.ofNat (leNat ((bs.drop (8 * l)).take 8))

theorem chunks_length (bs : List Nat) : (chunks bs).length = (bs.length + 7) / 8 := by simp [chunks]

theorem chunks_cons_eq (bs : List Nat) (h : bs ≠ []) :
    chunks bs = UInt64.ofNat (leNat (bs.take 8)) :: chunks (bs.drop 8) := by
  have hl : 0 < bs.length := List.length_pos_iff.mpr h
  have e : (bs.length + 7) / 8 = ((bs.drop 8).length + 7) / 8 + 1 := by
    simp only [List.length_drop]; omega
  unfold chunks
  rw [e, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, Nat.succ_eq_add_one, List.drop_drop]
  congr 4
  omega

/-- The limbs of the chunks are the little-endian value. -/
theorem limbsVal_chunks : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → limbsVal (chunks bs) = leNat bs
  | bs, h => by
    by_cases e : bs = []
    · subst e; simp [chunks, limbsVal, leNat]
    rw [chunks_cons_eq bs e, limbsVal]
    have h8 : ∀ b ∈ bs.take 8, b < 256 := fun b hb => h b (List.mem_of_mem_take hb)
    have lt := leNat_lt _ h8
    have hlen : (bs.take 8).length ≤ 8 := by simp
    have lt' : leNat (bs.take 8) < 2 ^ 64 :=
      lt_of_lt_of_le lt (by
        calc 256 ^ (bs.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) hlen
          _ = 2 ^ 64 := by norm_num)
    have := Nat.lt_irrefl 0
    have dl : (bs.drop 8).length < bs.length := by
      simp only [List.length_drop]; have := List.length_pos_iff.mpr e; omega
    have ih := limbsVal_chunks (bs.drop 8) (fun b hb => h b (List.mem_of_mem_drop hb))
    rw [ih, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt']
    conv => rhs; rw [← List.take_append_drop 8 bs]
    rw [leNat_append]
    by_cases h8' : 8 ≤ bs.length
    · rw [show (bs.take 8).length = 8 by simp; omega]; norm_num
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [leNat]
termination_by bs => bs.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr e; omega

/-- The bytes of one chunk: the chunk's bytes, zero-padded to 8. -/
theorem wordBytes_chunk (xs : List Nat) (h : ∀ b ∈ xs, b < 256) (hl : xs.length ≤ 8) :
    wordBytes (UInt64.ofNat (leNat xs)) = (xs ++ List.replicate (8 - xs.length) 0).map UInt8.ofNat := by
  have lt := leNat_lt xs h
  have lt' : leNat xs < 2 ^ 64 := lt_of_lt_of_le lt (by
    calc 256 ^ xs.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) hl
      _ = 2 ^ 64 := by norm_num)
  unfold wordBytes
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt']
  apply List.ext_getElem
  · simp <;> omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have key := leNat_byte xs h i
    have pw : (2 : Nat) ^ (8 * i) = 256 ^ i := by rw [Nat.pow_mul]
    rw [pw]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    rw [show (2 : Nat) ^ 8 = 256 by norm_num, key]
    by_cases hi : i < xs.length
    · rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
      exact (Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))).symm
    · rw [List.getD_eq_default _ _ (by omega), List.getElem_append_right (by omega)]
      simp

/-- The bytes of the chunks: the bytes, zero-padded to a whole word. -/
theorem wordsBytes_chunks : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) →
    ∃ pad, wordsBytes (chunks bs) = bs.map UInt8.ofNat ++ pad
  | bs, h => by
    by_cases e : bs = []
    · subst e; exact ⟨[], by simp [chunks, wordsBytes]⟩
    rw [chunks_cons_eq bs e]
    have h8 : ∀ b ∈ bs.take 8, b < 256 := fun b hb => h b (List.mem_of_mem_take hb)
    obtain ⟨pad, hp⟩ := wordsBytes_chunks (bs.drop 8) (fun b hb => h b (List.mem_of_mem_drop hb))
    simp only [wordsBytes, List.flatMap_cons] at hp ⊢
    rw [hp, wordBytes_chunk _ h8 (by simp)]
    by_cases h8' : 8 ≤ bs.length
    · refine ⟨pad, ?_⟩
      rw [show 8 - (bs.take 8).length = 0 by simp; omega]
      simp only [List.replicate_zero, List.append_nil, List.map_take, List.map_drop]
      rw [← List.append_assoc, List.take_append_drop]
    · refine ⟨List.replicate (8 - (bs.take 8).length) (UInt8.ofNat 0) ++ pad, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      rw [List.take_of_length_le (by omega)]
      simp [List.map_replicate]
termination_by bs => bs.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr e; omega

/-- The heap-binary bits: the first `size` bits of the chunks' bytes are those of the bytes. -/
theorem chunk_bits (bs : List Nat) (h : ∀ b ∈ bs, b < 256) {size : Nat}
    (hs : size ≤ (BitSlice.ofBytes (bs.map UInt8.ofNat)).bits.length) :
    (BitSlice.ofBytes (wordsBytes (chunks bs))).bits.take size =
      (BitSlice.ofBytes (bs.map UInt8.ofNat)).bits.take size := by
  obtain ⟨pad, hp⟩ := wordsBytes_chunks bs h
  rw [hp]
  simp only [BitSlice.ofBytes, List.flatMap_append]
  exact List.take_append_of_le_length hs

theorem ofBytes_length (bs : List UInt8) : (BitSlice.ofBytes bs).bits.length = 8 * bs.length := by
  simp only [BitSlice.ofBytes, List.length_flatMap, List.length_map, List.length_range]
  induction bs with
  | nil => simp
  | cons b bs ih => simp [List.sum_cons, ih]; omega

theorem u8_lt (bs : List Std.U8) : ∀ b ∈ bs.map (·.val), b < 256 := by
  intro b hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
  exact x.hBounds

theorem leWordOf_eq (bytes : List Std.U8) (l : Nat) :
    leWordOf bytes l = leNat (((bytes.map (·.val)).drop (8 * l)).take 8) := by
  simp [leWordOf, List.map_take, List.map_drop]


/-! ## The induction -/

theorem wordU_ofNat (x : Nat) : wordU (BitVec.ofNat 64 x) = UInt64.ofNat x := by
  unfold wordU
  apply UInt64.toNat_inj.mp
  rw [BitVec.toNat_ofNat, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod]

theorem u64_toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- An immediate the layout reads is in memory as that value. -/
theorem Loaded.imm {h : HeapView} {ro st A} (L : Loaded h ro st A) {ap : encode.verify.lits.Place}
    {k v : Nat} (hi : ImmAt ro st ap k v) :
    h.stable (A ap.readonly + 8 * (ap.offset.val / 8 + k)) = some (UInt64.ofNat v) ∧
    A ap.readonly % 8 = 0 ∧ A ap.readonly + 8 * (ap.offset.val / 8 + k) + 8 ≤ 2 ^ 64 ∧
    ap.offset.val / 8 + k < 2 ^ 29 := by
  obtain ⟨w, hw, rfl⟩ := hi
  obtain ⟨m, -, a8, b, b2⟩ := L.word hw
  exact ⟨m, a8, b, b2⟩

/-- A child slot holds a word representing the child. -/
theorem slot_repr {p : ssa.SsaProgram} {h : HeapView} {ro st A}
    {pl : Nat → Option encode.verify.lits.Place} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {k c : Nat} {v : FullVal}
    (hs : SlotOK p.literals.val ro st pl ap k c) (hv : (literalTable p)[c]? = some (some v))
    (ih : ∀ q, pl c = some q → FullRepr h (BitVec.ofNat 64 (addrOf A q)) v) :
    ∃ w : UInt64, h.stable (A ap.readonly + 8 * (ap.offset.val / 8 + k)) = some w ∧
      FullRepr h (BitVec.ofNat 64 w.toNat) v ∧ A ap.readonly % 8 = 0 ∧
      A ap.readonly + 8 * (ap.offset.val / 8 + k) + 8 ≤ 2 ^ 64 ∧ ap.offset.val / 8 + k < 2 ^ 29 := by
  obtain ⟨node, hn, hm⟩ := hs
  cases hi : immNat node with
  | some iv =>
    rw [hi] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    obtain ⟨m, -, a8, b, b2⟩ := L.word hw
    refine ⟨_, m, ?_, a8, b, b2⟩
    simp only [loadW]
    rw [u64_toNat_ofNat w.hBounds]
    exact immNat_repr hn hi hv
  | none =>
    rw [hi] at hm
    obtain ⟨q, hw, hq⟩ := hm
    obtain ⟨m, lt, a8, b, b2⟩ := L.word hw
    refine ⟨_, m, ?_, a8, b, b2⟩
    rw [u64_toNat_ofNat lt]
    exact ih q hq

/-- A slot the layout checks is inside the area. -/
theorem SlotOK.bound {lits : List ssa.LitNode} {h : HeapView} {ro st A}
    {pl : Nat → Option encode.verify.lits.Place} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {k c : Nat} (hs : SlotOK lits ro st pl ap k c) :
    ap.offset.val / 8 + k < 2 ^ 29 := by
  obtain ⟨node, -, hm⟩ := hs
  cases hi : immNat node with
  | some iv => rw [hi] at hm; exact (L.imm hm).2.2.2
  | none =>
    rw [hi] at hm
    obtain ⟨q, hw, -⟩ := hm
    exact (L.word hw).2.2.2.2

/-- The elements of a tuple, from slot `1 + k0` on. -/
theorem elems_repr {p : ssa.SsaProgram} {h : HeapView} {ro st A}
    {pl : Nat → Option encode.verify.lits.Place} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {j : Nat} {E : Array (Option FullVal)}
    (hE : ∀ c, E[c]? = if c < j then (literalTable p)[c]? else none) :
    ∀ (ids : List Std.U32) (vs : List FullVal) (k0 : Nat),
      (∀ c ∈ ids, c.val < j → ∀ cv, (literalTable p)[c.val]? = some (some cv) → ∀ q,
        pl c.val = some q → FullRepr h (BitVec.ofNat 64 (addrOf A q)) cv) →
      List.Forall₂ (fun (id : Std.U32) v => E[id.val]?.join = some v) ids vs →
      (∀ k (c : Std.U32), ids[k]? = some c → SlotOK p.literals.val ro st pl ap (1 + (k0 + k)) c.val) →
      FullReprElems h (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 * (1 + k0)) vs
  | [], [], _, _, .nil, _ => .nil
  | c :: ids, v :: vs, k0, ih, .cons hc rest, slots => by
    obtain ⟨hcj, hcv⟩ := earlier_child hE hc
    obtain ⟨w, hm, hr, -⟩ := slot_repr L (slots 0 c rfl) hcv (ih c (by simp) hcj v hcv)
    refine .cons ?_ hr ?_
    · convert hm using 2; omega
    · have := elems_repr L hE ids vs (k0 + 1) (fun c' hc' => ih c' (by simp [hc'])) rest
        (fun k c' hk => by
          have := slots (k + 1) c' (by simpa using hk)
          rwa [show k0 + (k + 1) = k0 + 1 + k by omega] at this)
      rwa [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 * (1 + (k0 + 1)) =
        A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 * (1 + k0) + 8 by ring] at this

/-- The words of a byte string, from word `k0` on. -/
theorem bytes_limbs {h : HeapView} {ro st A} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {k : Nat} {bytes : List Std.U8} (hb : BytesAt ro st ap k bytes) :
    ∀ l0, ∀ ws : List UInt64, ws = (chunks (bytes.map (·.val))).drop l0 →
      RefinesLimbs h.stable (A ap.readonly + 8 * (ap.offset.val / 8 + k + l0)) ws
  | l0, [], _ => .nil
  | l0, w :: ws, e => by
    have hl : l0 < (chunks (bytes.map (·.val))).length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
    have hw : w = (chunks (bytes.map (·.val)))[l0] := by
      rw [List.drop_eq_getElem_cons hl] at e; exact (List.cons.inj e).1
    rw [chunks_length, List.length_map] at hl
    obtain ⟨m, -⟩ := L.imm (hb l0 hl)
    refine .cons ?_ (?_)
    · rw [hw, show ap.offset.val / 8 + k + l0 = ap.offset.val / 8 + (k + l0) by omega, m]
      simp [chunks, leWordOf_eq]
    · have := bytes_limbs L hb (l0 + 1) ws (by
        rw [List.drop_eq_getElem_cons (by rw [chunks_length, List.length_map]; exact hl)] at e
        rw [← List.drop_drop]
        simp [(List.cons.inj e).2])
      rwa [show A ap.readonly + 8 * (ap.offset.val / 8 + k + (l0 + 1)) =
        A ap.readonly + 8 * (ap.offset.val / 8 + k + l0) + 8 by ring] at this

theorem limbs_words {h : HeapView} {ro st A} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {k : Nat} {bytes : List Std.U8} (hb : BytesAt ro st ap k bytes) :
    WordsAt h.stable (A ap.readonly + 8 * (ap.offset.val / 8 + k)) (chunks (bytes.map (·.val))) := by
  have r := bytes_limbs L hb 0 (chunks (bytes.map (·.val))) (by simp)
  simp only [Nat.add_zero] at r
  generalize A ap.readonly + 8 * (ap.offset.val / 8 + k) = a at r
  generalize chunks (bytes.map (·.val)) = ws at r
  induction ws generalizing a with
  | nil => trivial
  | cons w ws ih => cases r with | cons hm rest => exact ⟨hm, ih _ rest⟩

/-- A byte string of `n` words lies inside the area: `n < 2 ^ 29`. -/
theorem bytes_bound {h : HeapView} {ro st A} (L : Loaded h ro st A)
    {ap : encode.verify.lits.Place} {k : Nat} {bytes : List Std.U8} (hb : BytesAt ro st ap k bytes) :
    (bytes.length + 7) / 8 ≤ 2 ^ 29 := by
  by_cases e : (bytes.length + 7) / 8 = 0
  · omega
  obtain ⟨-, -, -, b⟩ := L.imm (hb ((bytes.length + 7) / 8 - 1) (by omega))
  omega

/-- A `mapM` over zipped pairs is the zip of the two `mapM`s. -/
theorem mapM_zip_pairs {f g : Std.U32 → Option FullVal} :
    ∀ {keys values : List Std.U32} {ps : List (FullVal × FullVal)}, keys.length = values.length →
      (keys.zip values).mapM (fun (kv : Std.U32 × Std.U32) =>
        (f kv.1).bind fun a => (g kv.2).bind fun b => some (a, b)) = some ps →
      ∃ ks vs, keys.mapM f = some ks ∧ values.mapM g = some vs ∧ ps = ks.zip vs
  | [], [], ps, _, h => by simp at h; subst h; exact ⟨[], [], rfl, rfl, rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | k :: keys, v :: values, ps, hl, h => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    cases ha : f k with
    | none => simp [ha] at h
    | some a =>
      cases hb : g v with
      | none => simp [ha, hb] at h
      | some b =>
        simp [ha, hb] at h
        obtain ⟨rest, hr, e⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj e
        obtain ⟨ks, vs, hks, hvs, e'⟩ := mapM_zip_pairs (by simpa using hl) hr
        exact ⟨a :: ks, b :: vs, by simp [List.mapM_cons, ha, hks], by simp [List.mapM_cons, hb, hvs],
          by simp [e']⟩

/-- **The value half of (1).** Every bound literal whose reachable nodes are covered is
represented by its place's address. -/
theorem repr_of_objOK {p : ssa.SsaProgram} {h : HeapView} {ro st A}
    {pl : Nat → Option encode.verify.lits.Place} (L : Loaded h ro st A)
    (objs : ∀ j ap node, pl j = some ap → p.literals.val[j]? = some node →
      ObjOK p.literals.val ro st pl ap node) (mk : MapKeysDistinct p) :
    ∀ j v ap, (literalTable p)[j]? = some (some v) → LitKindsCovered p j → pl j = some ap →
      FullRepr h (BitVec.ofNat 64 (addrOf A ap)) v := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro v ap hv kinds hp
  have hj : j < p.literals.val.length := by
    have := (Array.getElem?_eq_some_iff.mp hv).1
    rwa [literalTable_size] at this
  obtain ⟨node, hn⟩ : ∃ node, p.literals.val[j]? = some node := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨E, hE, hl⟩ := literalTable_at p hn
  rw [hv, Option.some.injEq] at hl
  have hO := objs j ap node hp hn
  have ih : ∀ c < j, ∀ cv, (literalTable p)[c]? = some (some cv) → c ∈ litChildren node →
      ∀ q, pl c = some q → FullRepr h (BitVec.ofNat 64 (addrOf A q)) cv :=
    fun c hcj cv hcv hc q hq => IH c hcj cv q hcv (kinds.child hn hc) hq
  -- the untagged base of the object
  have addr2 : ∀ (hb : ap.offset.val % 8 = 2),
      BitVec.ofNat 64 (addrOf A ap) =
        BitVec.ofNat 64 (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 2) := by
    intro hb; unfold addrOf; congr 1; omega
  cases node with
  | Cons hd tl =>
    obtain ⟨tag, s0, s1⟩ := hO
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, E[hd.val]?.join = some a ∧ E[tl.val]?.join = some b ∧
        v = .cons a b := by
      cases ha : E[hd.val]?.join with
      | none => simp [litNodeVal, ha] at hl
      | some a =>
        cases hb : E[tl.val]?.join with
        | none => simp [litNodeVal, ha, hb] at hl
        | some b => simp [litNodeVal, ha, hb] at hl; exact ⟨a, b, rfl, rfl, hl⟩
    obtain ⟨hdj, hdv⟩ := earlier_child hE ha
    obtain ⟨tlj, tlv⟩ := earlier_child hE hb
    obtain ⟨hw, hm, hr, a8, bd, -⟩ := slot_repr L s0 hdv (ih hd.val hdj a hdv (by simp [litChildren]))
    obtain ⟨tw, tm, tr, -⟩ := slot_repr L s1 tlv (ih tl.val tlj b tlv (by simp [litChildren]))
    have e : BitVec.ofNat 64 (addrOf A ap) =
        BitVec.ofNat 64 (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 1) := by
      unfold addrOf; congr 1; omega
    rw [e]
    refine FullRepr.cons (by omega) (by rw [base_eq] at bd; omega) ?_ ?_ hr tr
    · convert hm using 2; omega
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 1) by rw [base_eq]]
      exact tm
  | Tuple ids =>
    obtain ⟨tag, h0, slots⟩ := hO
    obtain ⟨vs, hvs, rfl⟩ : ∃ vs, ids.val.mapM (fun id : U32 => E[id.val]?.join) = some vs ∧
        v = .tuple vs := by
      cases hm : ids.val.mapM (fun id : U32 => E[id.val]?.join) with
      | none => simp [litNodeVal, hm] at hl
      | some vs => simp [litNodeVal, hm] at hl; exact ⟨vs, rfl, hl⟩
    have f2 := mapM_forall₂ hvs
    have len := f2.length_eq
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    rw [addr2 tag]
    have lenb : ids.val.length < 2 ^ 58 := by
      by_cases e : ids.val.length = 0
      · omega
      obtain ⟨c, hc⟩ : ∃ c, ids.val[ids.val.length - 1]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (slots _ c hc).bound L
      omega
    refine FullRepr.tuple (by omega) (by rw [Nat.add_zero] at bd; omega) (by omega) ?_ ?_
    · rw [← len]; convert m0 using 2 <;> simp <;> omega
    · have := elems_repr L hE ids.val vs 0
        (fun c hc hcj cv hcv q hq => ih c.val hcj cv hcv (by
          simp only [litChildren]; exact List.mem_map_of_mem hc) q hq) f2
        (fun k c hk => by simpa using slots k c hk)
      simpa using this
  | FloatBits b =>
    obtain ⟨tag, h0, h1⟩ := hO
    simp only [litNodeVal, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hl
    subst hl
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    obtain ⟨m1, -⟩ := L.imm h1
    rw [addr2 tag]
    apply FullRepr.of_legacy
    refine ⟨.floatBits (UInt64.ofNat b.val), ?_, rfl⟩
    have ew : wordU (BitVec.ofNat 64 (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 2)) =
        UInt64.ofNat (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 2) := by
      exact wordU_ofNat _
    rw [ew]
    refine RefinesVal.float (by omega) (by rw [Nat.add_zero] at bd; omega) ?_ ?_
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) =
        A ap.readonly + 8 * (ap.offset.val / 8 + 0) by omega, m0, UInt64.ofNat_toNat]
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 1) by rw [base_eq]]
      exact m1
  | BigInt neg mag =>
    obtain ⟨tag, big, h0, hb⟩ := hO
    simp only [litNodeVal, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hl
    subst hl
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    have nb := bytes_bound L hb
    rw [addr2 tag]
    apply FullRepr.of_legacy
    have ew : wordU (BitVec.ofNat 64 (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 2)) =
        UInt64.ofNat (A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 2) := by
      exact wordU_ofNat _
    rw [ew, foldr_mag]
    set m := leNat (mag.val.map (·.val))
    refine ⟨.int (if neg then -(m : Int) else m), ?_, rfl⟩
    have hlimbs := bytes_limbs L hb 0 (chunks (mag.val.map (·.val))) (by simp)
    simp only [Nat.add_zero] at hlimbs
    refine RefinesVal.bignum (limbs := chunks (mag.val.map (·.val))) (by omega)
      (by rw [Nat.add_zero] at bd; omega) ?_ ?_ ?_ ?_ ?_
    · unfold BigNotSmall at big; unfold IsFixnum fixMin fixMax
      cases neg <;> simp at big ⊢ <;> omega
    · rw [chunks_length, List.length_map]; omega
    · rw [chunks_length, List.length_map]
      have : (if (if neg = true then -(m : Int) else (m : Int)) < 0 then hdrBignumNeg else hdrBignumPos) =
          (if neg = true then hdrBignumNeg else hdrBignumPos) := by
        unfold BigNotSmall at big; cases neg <;> simp at big ⊢ <;> omega
      rw [this]; convert m0 using 2 <;> simp <;> omega
    · convert hlimbs using 1; omega
    · rw [limbsVal_chunks _ (u8_lt _)]
      cases neg <;> simp [m]
  | Binary bytes size =>
    obtain ⟨tag, h0, h1, hb⟩ := hO
    obtain ⟨s, hs, rfl⟩ : ∃ s, (BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).extract
        0 size.val = some s ∧ v = .bitstring s := by
      cases hx : (BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).extract 0 size.val with
      | none => simp [litNodeVal, hx] at hl
      | some s => simp [litNodeVal, hx] at hl; exact ⟨s, rfl, hl⟩
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    obtain ⟨m1, -⟩ := L.imm h1
    have nb := bytes_bound L hb
    have hw := limbs_words L hb
    rw [addr2 tag]
    have hsz := hs
    unfold BitSlice.extract at hsz
    split at hsz
    swap; · cases hsz
    rename_i bound
    cases hsz
    have hbytes : bytes.val.map (fun byte => UInt8.ofNat byte.val) =
        (bytes.val.map (·.val)).map UInt8.ofNat := by simp
    rw [ofBytes_length] at bound
    simp only [List.length_map, Nat.zero_add] at bound
    refine FullRepr.binary (by omega) (by rw [Nat.add_zero] at bd; omega) ?_
    have br := BinRoot.heap (h := h) (p := A ap.readonly + (ap.offset.val - ap.offset.val % 8))
      (bits := size.val) (ws := chunks (bytes.val.map (·.val)))
      (by rw [chunks_length, List.length_map]; omega)
      (by rw [chunks_length, List.length_map]; omega)
      (by rw [chunks_length, List.length_map, show (bytes.val.length + 7) / 8 + 1 = 1 + (bytes.val.length + 7) / 8 by omega]; convert m0 using 2 <;> simp <;> omega)
      (by rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 =
            A ap.readonly + 8 * (ap.offset.val / 8 + 1) by rw [base_eq]]; exact m1)
      (by rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 16 =
            A ap.readonly + 8 * (ap.offset.val / 8 + 2) by rw [base_eq]]; exact hw)
    rw [chunk_bits _ (u8_lt _) (by rw [ofBytes_length]; simp; omega)] at br
    simpa [hbytes] using br
  | Small x => exact absurd hO (by simp [ObjOK])
  | Atom x => exact absurd hO (by simp [ObjOK])
  | Nil => exact absurd hO (by simp [ObjOK])
  | Map keys values =>
    obtain ⟨tag, lenKV, h0, h1, kslots, vslots⟩ := hO
    obtain ⟨ks, vs, hks, hvs, rfl⟩ : ∃ ks vs, keys.val.mapM (fun id : U32 => E[id.val]?.join) = some ks ∧
        values.val.mapM (fun id : U32 => E[id.val]?.join) = some vs ∧
        v = .map (FullVal.canonPairs (ks.zip vs)) := by
      simp only [litNodeVal, lenKV, ne_eq, not_true_eq_false, ↓reduceIte, Option.pure_def,
        Option.bind_eq_bind] at hl
      obtain ⟨ps, hps, e⟩ := Option.bind_eq_some_iff.mp hl.symm
      cases Option.some.inj e
      obtain ⟨ks, vs, hks, hvs, e'⟩ := mapM_zip_pairs (f := fun id : U32 => E[id.val]?.join)
        (g := fun id : U32 => E[id.val]?.join) lenKV hps
      exact ⟨ks, vs, hks, hvs, by rw [e']⟩
    have fk := mapM_forall₂ hks
    have fv := mapM_forall₂ hvs
    have lk := fk.length_eq
    have lv := fv.length_eq
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    rw [addr2 tag]
    -- the number of pairs fits the meta word (each value slot is a word of the area)
    have lenb : keys.val.length < 2 ^ 56 := by
      by_cases e : keys.val.length = 0
      · omega
      obtain ⟨c, hc⟩ : ∃ c, keys.val[keys.val.length - 1]? = some c :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (kslots _ c hc).bound L
      omega
    obtain ⟨m1, -⟩ := L.imm (h1 lenb)
    have nd : ks.Nodup := by
      unfold MapKeysDistinct at mk
      exact mk j keys values hn ks (fk.imp fun {id kv} e => (earlier_child hE e).2)
    refine FullRepr.flatMap (n := keys.val.length) (by omega) (by rw [Nat.add_zero] at bd; omega)
      lenb lk.symm (by omega) ?_ ?_ ?_ ?_ nd (fun none => ?_)
    · convert m0 using 2 <;> simp <;> omega
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 1) by rw [base_eq], m1, UInt64.ofNat_toNat]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    · have := elems_repr L hE keys.val ks 1
        (fun c hc hcj cv hcv q hq => ih c.val hcj cv hcv (by
          simp only [litChildren]; exact List.mem_append_left _ (List.mem_map_of_mem hc)) q hq) fk
        (fun k c hk => kslots k c hk)
      rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 * (1 + 1) =
        A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 16 by ring] at this
      exact this
    · have := elems_repr L hE values.val vs (1 + keys.val.length)
        (fun c hc hcj cv hcv q hq => ih c.val hcj cv hcv (by
          simp only [litChildren]; exact List.mem_append_right _ (List.mem_map_of_mem hc)) q hq) fv
        (fun k c hk => vslots k c hk)
      rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 * (1 + (1 + keys.val.length)) =
        A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 16 + 8 * keys.val.length by ring] at this
      exact this
    · -- a literal lies in the constant area: its key order is not a premise
      obtain ⟨w0, hw0, -⟩ := h0
      have := L.lit hw0
      rw [Nat.add_zero, show A ap.readonly + 8 * (ap.offset.val / 8) =
        A ap.readonly + (ap.offset.val - ap.offset.val % 8) by omega, none] at this
      cases this
  | ExternalFun m f a =>
    have ha : a.val < 256 := kinds j _ (.refl j) hn
    simp only [litNodeVal, Option.pure_def, Option.some.injEq] at hl
    subst hl
    obtain ⟨tag, h0, h1, h2, h3⟩ := hO
    obtain ⟨m0, a8, bd, -⟩ := L.imm h0
    obtain ⟨m1, -⟩ := L.imm h1
    obtain ⟨m2, -⟩ := L.imm h2
    obtain ⟨m3, -⟩ := L.imm h3
    rw [addr2 tag]
    have hm : m.val < 2 ^ 57 := Nat.lt_trans (by exact m.hmax) (by decide)
    have hf : f.val < 2 ^ 57 := Nat.lt_trans (by exact f.hmax) (by decide)
    refine FullRepr.exportFun (by omega) (by rw [Nat.add_zero] at bd; omega) ?_ hm ?_ hf ?_ ha ?_
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) =
        A ap.readonly + 8 * (ap.offset.val / 8 + 0) by omega, m0, UInt64.ofNat_toNat]
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 8 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 1) by rw [base_eq], m1, UInt64.ofNat_toNat]
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 16 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 2) by rw [base_eq], m2, UInt64.ofNat_toNat]
    · rw [show A ap.readonly + (ap.offset.val - ap.offset.val % 8) + 24 =
        A ap.readonly + 8 * (ap.offset.val / 8 + 3) by rw [base_eq], m3, UInt64.ofNat_toNat]
  | NativeRecord m n e fs vs => exact False.elim (kinds j _ (.refl j) hn)


/-- A covered object has its word 0 (the header or the head): where the composition reads the
object's address bound. -/
theorem ObjOK.word0 {lits : List ssa.LitNode} {ro : List Std.U64} {st : List encode.verify.lits.Word}
    {pl : Nat → Option encode.verify.lits.Place} {q : encode.verify.lits.Place} {node : ssa.LitNode}
    (h : ObjOK lits ro st pl q node)
    (k : match node with
      | .ExternalFun _ _ a => a.val < 256
      | .NativeRecord .. => False
      | _ => True) : ∃ x, wordAt ro st q 0 = some x := by
  cases node with
  | Cons hd tl =>
    obtain ⟨-, ⟨nd, -, hm⟩, -⟩ := h
    cases hi : immNat nd with
    | some v => rw [hi] at hm; obtain ⟨w, hw, -⟩ := hm; exact ⟨_, hw⟩
    | none => rw [hi] at hm; obtain ⟨r, hw, -⟩ := hm; exact ⟨_, hw⟩
  | FloatBits b => obtain ⟨-, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | BigInt n m => obtain ⟨-, -, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | Binary b z => obtain ⟨-, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | Tuple es => obtain ⟨-, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | Small _ => exact h.elim
  | Atom _ => exact h.elim
  | Nil => exact h.elim
  | Map ks vs => obtain ⟨-, -, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | ExternalFun _ _ _ => obtain ⟨-, ⟨w, hw, -⟩, -⟩ := h; exact ⟨_, hw⟩
  | NativeRecord _ _ _ _ _ => exact k.elim

/-- **LIT-NONIMM of a covered object**: in an aligned area its address is a list or boxed pointer, never an
immediate (`lits.rs` `object` checks the primary tag of the symbol's offset). -/
theorem ObjOK.ptr {lits : List ssa.LitNode} {ro : List Std.U64} {st : List encode.verify.lits.Word}
    {pl : Nat → Option encode.verify.lits.Place} {q : encode.verify.lits.Place} {node : ssa.LitNode}
    (h : ObjOK lits ro st pl q node)
    (k : match node with
      | .ExternalFun _ _ a => a.val < 256
      | .NativeRecord .. => False
      | _ => True) {A : Bool → Nat} (al : A q.readonly % 8 = 0) :
    BitVec.ofNat 64 (addrOf A q) &&& 3#64 ≠ 3#64 := by
  have tag : q.offset.val % 8 = 1 ∨ q.offset.val % 8 = 2 := by
    cases node with
    | Cons _ _ => exact .inl h.1
    | FloatBits _ => exact .inr h.1
    | BigInt _ _ => exact .inr h.1
    | Binary _ _ => exact .inr h.1
    | Tuple _ => exact .inr h.1
    | Map _ _ => exact .inr h.1
    | Small _ => exact h.elim
    | Atom _ => exact h.elim
    | Nil => exact h.elim
    | ExternalFun _ _ _ => exact .inr h.1
    | NativeRecord _ _ _ _ _ => exact k.elim
  intro e
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at e
  unfold addrOf at e
  omega

end BeamcProofs.Top.LitValue
