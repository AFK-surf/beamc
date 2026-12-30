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

mutual
theorem fullRepr_shape {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    TermShape v :=
  match r with
  | .legacy ⟨old, _, e⟩ _ => e ▸ ofVal_shape old
  | .binary .. => .bitstring _
  | .subBinary .. => .bitstring _
  | .cons _ _ _ _ hr tr => .cons (fullRepr_shape hr) (fullRepr_shape tr)
  | .tuple _ _ _ _ el => .tuple (fullReprElems_shape el)
  | .closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el => .fn (fullReprElems_shape el)
  | .exportFun .. => .fn (fun _ hx => by simp at hx)
  | .entity _ _ e => by cases e <;> constructor
  | .port _ => .port _
  | .flatMap _ _ _ _ _ _ _ ek ev _ _ =>
    .map (fun p hp => fullReprElems_shape ek _ (List.of_mem_zip (mem_canonPairs hp)).1)
      (fun p hp => fullReprElems_shape ev _ (List.of_mem_zip (mem_canonPairs hp)).2)
  | .hamtMap _ _ _ _ _ _ _ _ kids _ =>
    .map (fun p hp => (hamtKids_shape kids p (mem_canonPairs hp)).1)
      (fun p hp => (hamtKids_shape kids p (mem_canonPairs hp)).2)
termination_by structural r

theorem fullReprElems_shape {h : HeapView} {a : Nat} {es : List FullVal}
    (r : FullReprElems h a es) : ∀ x ∈ es, TermShape x :=
  match r with
  | .nil => fun x hx => by simp at hx
  | .cons _ r rest => fun x hx =>
    (List.mem_cons.mp hx).elim (fun e => e ▸ fullRepr_shape r) (fun hx => fullReprElems_shape rest x hx)
termination_by structural r

theorem hamtKids_shape {h : HeapView} {path slots : List Nat} {a c : Nat}
    {es : List (FullVal × FullVal)} (r : HamtKids h path slots a c es) : ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2 :=
  match r with
  | .nil => fun p hp => by simp at hp
  | .leaf _ _ _ _ _ rk rv _ rest => fun p hp =>
    (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨fullRepr_shape rk, fullRepr_shape rv⟩)
      (fun hp => hamtKids_shape rest p hp)
  | .node _ _ _ nd rest => fun p hp =>
    (List.mem_append.mp hp).elim (fun hp => hamtNode_shape nd p hp) (fun hp => hamtKids_shape rest p hp)
termination_by structural r

theorem hamtNode_shape {h : HeapView} {path : List Nat} {q : Nat} {es : List (FullVal × FullVal)}
    (r : HamtNode h path q es) : ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2 :=
  match r with
  | .inner _ _ _ _ _ kids => fun p hp => hamtKids_shape kids p hp
  | .collision _ _ _ _ _ _ prs => fun p hp => hamtPairs_shape prs p hp
termination_by structural r

theorem hamtPairs_shape {h : HeapView} {a : Nat} {es : List (FullVal × FullVal)}
    (r : HamtPairs h a es) : ∀ p ∈ es, TermShape p.1 ∧ TermShape p.2 :=
  match r with
  | .nil => fun p hp => by simp at hp
  | .cons _ _ rk rv rest => fun p hp =>
    (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨fullRepr_shape rk, fullRepr_shape rv⟩)
      (fun hp => hamtPairs_shape rest p hp)
termination_by structural r
end

/-- **TERM-LANE**: a value a `Term` word represents has the `Term` lane, at every heap view (`termL` of the
cut walk's event theorems). -/
theorem termLane {h : HeapView} : ∀ w v, LaneRepr h .Term w v → BeamcProofs.SsaSym.valLane v = .Term :=
  fun _ _ r => BeamcProofs.SsaSym.termShape_valLane (fullRepr_shape r)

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
