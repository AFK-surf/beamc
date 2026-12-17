import BeamcProofs.Sim.FullRepr
import BeamcProofs.Spec.FullValueOrder
import BeamcProofs.SsaSym.Denote

/-!
# A represented value has its lane (`LaneRepr` ⇒ `LaneValue`)

A word that represents a value in the `Term` lane (`FullRepr`) represents a term
(`FullVal.TermShape`): legacy leaves are images of the old term universe (`ofVal`), binaries are
bitstrings, cons cells and tuples hold terms. The other lanes fix the value's constructor. Used for
the entry's `EnvTyped` (`BootOk.argsRepr`).
-/

namespace BeamcProofs.CertCheck.BootShape

open BeamcProofs.Spec
open BeamcProofs.Spec.FullVal (TermShape ofVal ofVals ofPairs canonPairs insertKey mem_insertKey)
open BeamcProofs.Sim (FullRepr FullReprElems LaneRepr HeapView HamtKids HamtNode HamtPairs)

theorem mem_foldl_insertKey {p : FullVal × FullVal} :
    ∀ (es acc : List (FullVal × FullVal)),
      p ∈ es.foldl (fun acc (kv : FullVal × FullVal) => insertKey kv.1 kv.2 acc) acc →
        p ∈ acc ∨ p ∈ es
  | [], acc, h => .inl h
  | (k, v) :: rest, acc, h => by
    rcases mem_foldl_insertKey rest _ h with h | h
    · rcases mem_insertKey h with rfl | h
      · exact .inr (List.mem_cons_self ..)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_canonPairs {es : List (FullVal × FullVal)} {p : FullVal × FullVal}
    (h : p ∈ canonPairs es) : p ∈ es := by
  unfold canonPairs at h
  rcases mem_foldl_insertKey es [] h with h | h
  · cases h
  · exact h

mutual
theorem ofVal_shape : ∀ v : Val, TermShape (ofVal v)
  | .int n => by simp only [ofVal]; exact .int n
  | .floatBits b => by simp only [ofVal]; exact .floatBits b
  | .atom a => by simp only [ofVal]; exact .atom a
  | .nil => by simp only [ofVal]; exact .nil
  | .cons h t => by simp only [ofVal]; exact .cons (ofVal_shape h) (ofVal_shape t)
  | .tuple es => by simp only [ofVal]; exact .tuple (ofVals_shape es)
  | .binary bs => by simp only [ofVal]; exact .bitstring _
  | .map es => by
    simp only [ofVal]
    exact .map (fun e he => (ofPairs_shape es e (mem_canonPairs he)).1)
      (fun e he => (ofPairs_shape es e (mem_canonPairs he)).2)
  | .pid i => by simp only [ofVal]; exact .pid _
  | .fn e env => by simp only [ofVal]; exact .fn (ofVals_shape env)

theorem ofVals_shape : ∀ (l : List Val), ∀ x ∈ ofVals l, TermShape x
  | [], x, hx => by simp [ofVals] at hx
  | v :: vs, x, hx => by
    simp only [ofVals, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ofVal_shape v
    · exact ofVals_shape vs x hx

theorem ofPairs_shape : ∀ (l : List (Val × Val)), ∀ p ∈ ofPairs l, TermShape p.1 ∧ TermShape p.2
  | [], p, hp => by simp [ofPairs] at hp
  | (k, v) :: rest, p, hp => by
    simp only [ofPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨ofVal_shape k, ofVal_shape v⟩
    · exact ofPairs_shape rest p hp
end

/-- A binding of `canonPairs es` is a binding of `es`. -/
theorem mem_canonPairs {es : List (FullVal × FullVal)} {p : FullVal × FullVal}
    (h : p ∈ FullVal.canonPairs es) : p ∈ es := by
  unfold FullVal.canonPairs at h
  have key : ∀ (es acc : List (FullVal × FullVal)),
      p ∈ es.foldl (fun acc (kv : FullVal × FullVal) => FullVal.insertKey kv.1 kv.2 acc) acc →
        p ∈ acc ∨ p ∈ es := by
    intro es
    induction es with
    | nil => intro acc h; exact .inl h
    | cons kv rest ih =>
      intro acc h
      rcases ih _ h with h | h
      · rcases FullVal.mem_insertKey h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key es [] h with h | h
  · simp at h
  · exact h

mutual
theorem fullRepr_shape {h : HeapView} : ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → TermShape v
  | _, _, .legacy ⟨old, _, e⟩ _ => e ▸ ofVal_shape old
  | _, _, .binary .. => .bitstring _
  | _, _, .subBinary .. => .bitstring _
  | _, _, .cons _ _ _ _ hr tr => .cons (fullRepr_shape hr) (fullRepr_shape tr)
  | _, _, .tuple _ _ _ _ el => .tuple (fullReprElems_shape el)
  | _, _, .closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el => .fn (fullReprElems_shape el)
  | _, _, .flatMap _ _ _ _ _ _ _ ek ev _ =>
    .map (fun p hp => by
        obtain ⟨hk, -⟩ := List.of_mem_zip (mem_canonPairs hp)
        exact fullReprElems_shape ek _ hk)
      (fun p hp => by
        obtain ⟨-, hv⟩ := List.of_mem_zip (mem_canonPairs hp)
        exact fullReprElems_shape ev _ hv)
  | _, _, .hamtMap _ _ _ _ _ _ _ _ kids _ =>
    .map (fun p hp => (hamtKids_shape kids p (mem_canonPairs hp)).1)
      (fun p hp => (hamtKids_shape kids p (mem_canonPairs hp)).2)

theorem fullReprElems_shape {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es → ∀ x ∈ es, TermShape x
  | _, _, .nil, x, hx => by simp at hx
  | _, _, .cons _ r rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fullRepr_shape r
    · exact fullReprElems_shape rest x hx

theorem hamtKids_shape {h : HeapView} :
    ∀ {a c : Nat} {es : List (FullVal × FullVal)}, HamtKids h a c es →
      ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2
  | _, _, _, .nil, p, hp => by simp at hp
  | _, _, _, .leaf _ _ _ _ _ rk rv rest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fullRepr_shape rk, fullRepr_shape rv⟩
    · exact hamtKids_shape rest p hp
  | _, _, _, .node _ _ _ nd rest, p, hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hamtNode_shape nd p hp
    · exact hamtKids_shape rest p hp

theorem hamtNode_shape {h : HeapView} :
    ∀ {q : Nat} {es : List (FullVal × FullVal)}, HamtNode h q es →
      ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2
  | _, _, .inner _ _ _ _ kids, p, hp => hamtKids_shape kids p hp
  | _, _, .collision _ _ _ _ prs, p, hp => hamtPairs_shape prs p hp

theorem hamtPairs_shape {h : HeapView} :
    ∀ {a : Nat} {es : List (FullVal × FullVal)}, HamtPairs h a es →
      ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2
  | _, _, .nil, p, hp => by simp at hp
  | _, _, .cons _ _ rk rv rest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fullRepr_shape rk, fullRepr_shape rv⟩
    · exact hamtPairs_shape rest p hp
end

/-- **A represented value has its lane.** -/
theorem laneValue_of_laneRepr {h : HeapView} {t : BeamcCore.Opt.ssa.ValType} {w : BitVec 64}
    {x : FullVal} (r : LaneRepr h t w x) : BeamcProofs.SsaSym.LaneValue t x := by
  cases t with
  | Term => exact BeamcProofs.SsaSym.laneValue_term (fullRepr_shape r)
  | I64 => rw [show x = _ from r]; exact BeamcProofs.SsaSym.laneValue_i64 _
  | F64 => rw [show x = _ from r]; exact BeamcProofs.SsaSym.laneValue_f64 _
  | Bool =>
    rcases r with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact BeamcProofs.SsaSym.laneValue_bool _
    · exact BeamcProofs.SsaSym.laneValue_bool _
  | RawHeapPtr => exact r.elim

end BeamcProofs.CertCheck.BootShape
