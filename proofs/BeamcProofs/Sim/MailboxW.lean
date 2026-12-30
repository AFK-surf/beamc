/-
The machine's mailbox (F2): `Spec.Mailbox` over message words.

beamrt's `MsgQueue` (`mailbox.rs:698`) keeps two lanes (priority, ordinary) with their own scan
cursors (`cur_prio` / `cur_ord`), the peeked lane (`peeked`, a lane and a position, not a copy of a
term), and the receive markers (`marker_*`). `Spec.Mailbox` (`Spec/FullRuntime.lean`) models exactly
that over terms; `MailboxW` is the same structure over the message *words* the process holds (GC
roots, in arrival order), with the same operations written word for word. The peeked message is
kept as its arrival id and lane, as beamrt keeps it: the only words are the messages'.

`MailboxW.Repr h mbw mb` decodes it (each word `FullRepr` its message's value, every other field
equal), on a well-formed Spec mailbox (`Mailbox.WF`: arrival ids increasing and below
`nextMessage`, the peeked message one of the messages). Every operation commutes with `Repr`, and
every Spec operation keeps `WF`: the receive rows of `MachEv` and the FullSsa receive primitives
move related mailboxes to related mailboxes.
-/
import BeamcProofs.Sim.FullRepr
import BeamcProofs.Spec.FullRuntime

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- A message as the process holds it: arrival id, lane, word. -/
structure MsgW where
  id : Nat
  priority : Bool
  word : BitVec 64

/-- `Spec.Mailbox` over message words; the peeked message by arrival id and lane. -/
structure MailboxW where
  messages : List MsgW := []
  nextMessage : Nat := 0
  nextMarker : Nat := 0
  priorityCursor : Nat := 0
  ordinaryCursor : Nat := 0
  peeked : Option (Nat × Bool) := none
  markers : List ReceiveMarker := []
  since : Option Nat := none

namespace MailboxW

def enqueue (mb : MailboxW) (priority : Bool) (word : BitVec 64) : MailboxW :=
  { mb with
    messages := mb.messages ++ [⟨mb.nextMessage, priority, word⟩]
    nextMessage := mb.nextMessage + 1 }

def peek (mb : MailboxW) : Option MsgW :=
  (mb.messages.find? fun m => m.priority && m.id ≥ mb.priorityCursor).orElse fun _ =>
    mb.messages.find? fun m => !m.priority && m.id ≥ mb.ordinaryCursor

/-- `loop_rec`'s bookkeeping (`Mailbox.setPeeked`). -/
def setPeeked (mb : MailboxW) (m : Option MsgW) : MailboxW :=
  { mb with
    peeked := m.map fun m => (m.id, m.priority)
    since := if m.isSome then none else some mb.nextMessage }

/-- A wait that follows no scan begins (`Mailbox.listen`). -/
def listen (mb : MailboxW) : MailboxW := { mb with since := some mb.nextMessage }

/-- A new message has ended the wait (`Mailbox.heard`). -/
def heard (mb : MailboxW) : MailboxW := { mb with since := none }

def advance (mb : MailboxW) : MailboxW :=
  match mb.peeked with
  | none => mb
  | some (id, priority) =>
    if priority then { mb with priorityCursor := id + 1, peeked := none }
    else { mb with ordinaryCursor := id + 1, peeked := none }

def reset (mb : MailboxW) : MailboxW :=
  { mb with priorityCursor := 0, ordinaryCursor := 0, peeked := none, since := none }

def remove (mb : MailboxW) : Option (BitVec 64 × MailboxW) := do
  let (id, _) ← mb.peeked
  let msg ← mb.messages.find? (·.id == id)
  return (msg.word, { mb.reset with messages := mb.messages.filter (·.id != id) })

def reserve (mb : MailboxW) (slots : Nat) : Nat × MailboxW :=
  let markers := mb.markers ++ [⟨mb.nextMarker, mb.nextMessage, none⟩]
  (mb.nextMarker, { mb with nextMarker := mb.nextMarker + 1,
                            markers := markers.drop (markers.length - slots) })

def bind (mb : MailboxW) (id : Nat) (ref : EntityId) : MailboxW :=
  { mb with markers := mb.markers.map fun m =>
      if m.id = id then { m with reference := some ref } else m }

def useMarker (mb : MailboxW) (ref : EntityId) : MailboxW :=
  match mb.markers.find? (·.reference == some ref) with
  | none => mb
  | some marker =>
    { mb with priorityCursor := marker.after, ordinaryCursor := marker.after, peeked := none, since := none }

def clearMarker (mb : MailboxW) (ref : EntityId) : MailboxW :=
  { mb with markers := mb.markers.eraseP (·.reference == some ref) }

/-- The words the process holds (GC roots), in arrival order. -/
def words (mb : MailboxW) : List (BitVec 64) := mb.messages.map (·.word)

/-- The arrivals of a fetch: words `ws` enqueued in order, each on its lane in `lanes`. -/
def arrive (mb : MailboxW) (ws : List (BitVec 64)) (lanes : List Bool) : MailboxW :=
  (ws.zip lanes).foldl (fun mb p => mb.enqueue p.2 p.1) mb

@[simp] theorem arrive_nil (mb : MailboxW) (lanes : List Bool) : mb.arrive [] lanes = mb := rfl

@[simp] theorem arrive_nil_lanes (mb : MailboxW) (ws : List (BitVec 64)) : mb.arrive ws [] = mb := by
  simp [arrive]

/-- Everything but the words: what a collection keeps and arrivals extend. -/
def ctl (mb : MailboxW) :
    List (Nat × Bool) × Nat × Nat × Nat × Nat × Option (Nat × Bool) ×
      List ReceiveMarker × Option Nat :=
  (mb.messages.map fun m => (m.id, m.priority), mb.nextMessage, mb.nextMarker, mb.priorityCursor,
    mb.ordinaryCursor, mb.peeked, mb.markers, mb.since)

end MailboxW

/-! ## Well-formed Spec mailboxes -/

namespace MailboxWF

/-- **A well-formed Spec mailbox**: arrival ids increase and stay below `nextMessage`, and the
peeked message is one of the messages. Every Spec operation keeps it (below). -/
structure _root_.BeamcProofs.Spec.Mailbox.WF (mb : Mailbox) : Prop where
  sorted : mb.messages.Pairwise (fun a b => a.id < b.id)
  below : ∀ m ∈ mb.messages, m.id < mb.nextMessage
  peekedIn : ∀ m, mb.peeked = some m → m ∈ mb.messages

theorem wf_empty : Mailbox.WF {} := ⟨.nil, by simp, by simp⟩

theorem find?_mem {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) :
    a ∈ l := List.mem_of_find?_eq_some h

theorem wf_enqueue {mb : Mailbox} (w : mb.WF) (priority : Bool) (v : FullVal) :
    (mb.enqueue priority v).WF := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mailbox.enqueue]
    refine List.pairwise_append.mpr ⟨w.sorted, .cons (by simp) .nil, ?_⟩
    intro a ha b hb
    simp at hb; subst hb; exact w.below a ha
  · intro m hm
    simp only [Mailbox.enqueue, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · exact Nat.lt_succ_of_lt (w.below m hm)
    · exact Nat.lt_succ_self _
  · intro m hm
    exact List.mem_append_left _ (w.peekedIn m hm)

theorem wf_setPeeked {mb : Mailbox} (w : mb.WF) {m : Option Message}
    (hm : ∀ x, m = some x → x ∈ mb.messages) : (mb.setPeeked m).WF :=
  ⟨w.sorted, w.below, hm⟩

theorem wf_peek {mb : Mailbox} (w : mb.WF) : (mb.setPeeked mb.peek).WF := by
  refine wf_setPeeked w fun x hx => ?_
  unfold Mailbox.peek at hx
  cases h1 : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) with
  | some y => rw [h1] at hx; cases hx; exact find?_mem h1
  | none => rw [h1] at hx; exact find?_mem (by simpa using hx)

theorem wf_advance {mb : Mailbox} (w : mb.WF) : mb.advance.WF := by
  unfold Mailbox.advance
  cases mb.peeked with
  | none => exact w
  | some msg =>
    simp only
    split
    · exact ⟨w.sorted, w.below, by simp⟩
    · exact ⟨w.sorted, w.below, by simp⟩

theorem wf_reset {mb : Mailbox} (w : mb.WF) : mb.reset.WF := ⟨w.sorted, w.below, by simp [Mailbox.reset]⟩

theorem wf_listen {mb : Mailbox} (w : mb.WF) : mb.listen.WF := ⟨w.sorted, w.below, w.peekedIn⟩

theorem wf_heard {mb : Mailbox} (w : mb.WF) : mb.heard.WF := ⟨w.sorted, w.below, w.peekedIn⟩

theorem wf_remove {mb : Mailbox} (w : mb.WF) {v : FullVal} {mb' : Mailbox}
    (h : mb.remove = some (v, mb')) : mb'.WF := by
  unfold Mailbox.remove at h
  cases hp : mb.peeked with
  | none => rw [hp] at h; simp at h
  | some msg =>
    rw [hp] at h
    simp at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨w.sorted.filter _, fun m hm => w.below m (List.mem_filter.mp hm).1, by simp [Mailbox.reset]⟩

theorem wf_reserve {mb : Mailbox} (w : mb.WF) (slots : Nat) : (mb.reserve slots).2.WF :=
  ⟨w.sorted, w.below, w.peekedIn⟩

theorem wf_bind {mb : Mailbox} (w : mb.WF) (id : Nat) (ref : EntityId) : (mb.bind id ref).WF :=
  ⟨w.sorted, w.below, w.peekedIn⟩

theorem wf_useMarker {mb : Mailbox} (w : mb.WF) (ref : EntityId) : (mb.useMarker ref).WF := by
  unfold Mailbox.useMarker
  cases mb.markers.find? (fun x => x.reference == some ref) with
  | none => exact w
  | some marker => exact ⟨w.sorted, w.below, by simp⟩

theorem wf_clearMarker {mb : Mailbox} (w : mb.WF) (ref : EntityId) : (mb.clearMarker ref).WF :=
  ⟨w.sorted, w.below, w.peekedIn⟩

theorem find_id {msg : Message} :
    ∀ {l : List Message}, l.Pairwise (fun a b => a.id < b.id) → msg ∈ l →
      l.find? (·.id == msg.id) = some msg
  | [], _, h => by simp at h
  | a :: l, sorted, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hl
    · simp
    · have hlt : a.id < msg.id := (List.pairwise_cons.mp sorted).1 msg hl
      rw [List.find?_cons_of_neg (by simp; omega)]
      exact find_id (List.pairwise_cons.mp sorted).2 hl

/-- In a well-formed mailbox the peeked message is the message with its id. -/
theorem find_peeked {mb : Mailbox} (w : mb.WF) {msg : Message} (hp : mb.peeked = some msg) :
    mb.messages.find? (·.id == msg.id) = some msg :=
  find_id w.sorted (w.peekedIn msg hp)

end MailboxWF

namespace MailboxW

/-! ## Decoding -/

/-- A message word decodes to the message: same id and lane, the word represents the value. -/
def MsgRepr (h : HeapView) (m : MsgW) (v : Message) : Prop :=
  m.id = v.id ∧ m.priority = v.priority ∧ FullRepr h m.word v.value

/-- **The machine mailbox decodes to the Spec mailbox.** -/
structure Repr (h : HeapView) (mbw : MailboxW) (mb : Mailbox) : Prop where
  messages : List.Forall₂ (MsgRepr h) mbw.messages mb.messages
  nextMessage : mbw.nextMessage = mb.nextMessage
  nextMarker : mbw.nextMarker = mb.nextMarker
  priorityCursor : mbw.priorityCursor = mb.priorityCursor
  ordinaryCursor : mbw.ordinaryCursor = mb.ordinaryCursor
  peeked : mbw.peeked = mb.peeked.map fun m => (m.id, m.priority)
  markers : mbw.markers = mb.markers
  since : mbw.since = mb.since
  wf : mb.WF

theorem rel_cases {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) : (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some hxy => exact .inr ⟨_, _, rfl, rfl, hxy⟩

/-- The empty mailboxes correspond. -/
theorem repr_empty (h : HeapView) : Repr h {} {} :=
  ⟨.nil, rfl, rfl, rfl, rfl, rfl, rfl, rfl, MailboxWF.wf_empty⟩

theorem repr_enqueue {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb)
    (priority : Bool) {w : BitVec 64} {v : FullVal} (hv : FullRepr h w v) :
    Repr h (mbw.enqueue priority w) (mb.enqueue priority v) := by
  refine ⟨?_, by simp [enqueue, Mailbox.enqueue, r.nextMessage], r.nextMarker, r.priorityCursor,
    r.ordinaryCursor, r.peeked, r.markers, r.since, MailboxWF.wf_enqueue r.wf priority v⟩
  simp only [enqueue, Mailbox.enqueue]
  exact List.rel_append r.messages (.cons ⟨r.nextMessage, rfl, hv⟩ .nil)

/-- `find?` over related lists with predicates that agree on related elements. -/
theorem find?_rel {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, R a b → p a = q b) →
      Option.Rel R (l₁.find? p) (l₂.find? q)
  | [], [], .nil, _ => .none
  | a :: l₁, b :: l₂, .cons hab hl, hpq => by
    simp only [List.find?_cons, hpq a b hab]
    cases q b
    · exact find?_rel hl hpq
    · exact .some hab

theorem repr_peek {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Option.Rel (MsgRepr h) mbw.peek mb.peek := by
  have hp := find?_rel (p := fun m : MsgW => m.priority && m.id ≥ mbw.priorityCursor)
    (q := fun m : Message => m.priority && m.id ≥ mb.priorityCursor) r.messages
    (fun a b hab => by rw [hab.1, hab.2.1, r.priorityCursor])
  have ho := find?_rel (p := fun m : MsgW => !m.priority && m.id ≥ mbw.ordinaryCursor)
    (q := fun m : Message => !m.priority && m.id ≥ mb.ordinaryCursor) r.messages
    (fun a b hab => by rw [hab.1, hab.2.1, r.ordinaryCursor])
  unfold peek Mailbox.peek
  rcases rel_cases hp with ⟨ha, hb⟩ | ⟨x, y, ha, hb, hxy⟩
  · rw [ha, hb]; simpa using ho
  · rw [ha, hb]; exact .some hxy

/-- `loop_rec`: the peek, remembered (`FullPrim` `.loopRec`). -/
theorem repr_setPeek {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h (mbw.setPeeked mbw.peek) (mb.setPeeked mb.peek) := by
  refine ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, ?_,
    r.markers, ?_, MailboxWF.wf_peek r.wf⟩ <;>
  simp only [setPeeked, Mailbox.setPeeked, r.nextMessage]
  all_goals rcases rel_cases (repr_peek r) with ⟨ha, hb⟩ | ⟨x, y, ha, hb, hxy⟩
  all_goals rw [ha, hb]
  all_goals first | rfl | simp [hxy.1, hxy.2.1]

/-- A failed `loop_rec` forgets the peeked message. -/
theorem repr_clearPeek {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h (mbw.setPeeked none) (mb.setPeeked none) :=
  ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, rfl, r.markers,
    congrArg some r.nextMessage, MailboxWF.wf_setPeeked r.wf (by simp)⟩

theorem repr_listen {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h mbw.listen mb.listen :=
  ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers,
    congrArg some r.nextMessage, MailboxWF.wf_listen r.wf⟩

theorem repr_heard {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h mbw.heard mb.heard :=
  ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers,
    rfl, MailboxWF.wf_heard r.wf⟩

theorem repr_advance {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h mbw.advance mb.advance := by
  have hp := r.peeked
  unfold advance Mailbox.advance
  cases hb : mb.peeked with
  | none => rw [hb] at hp; rw [hp]; exact r
  | some msg =>
    rw [hb] at hp; rw [hp]
    simp only [Option.map_some]
    split
    · exact ⟨r.messages, r.nextMessage, r.nextMarker, rfl, r.ordinaryCursor, rfl, r.markers, r.since,
        ⟨r.wf.sorted, r.wf.below, by simp⟩⟩
    · exact ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, rfl, rfl, r.markers, r.since,
        ⟨r.wf.sorted, r.wf.below, by simp⟩⟩

theorem repr_reset {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Repr h mbw.reset mb.reset :=
  ⟨r.messages, r.nextMessage, r.nextMarker, rfl, rfl, rfl, r.markers, rfl, MailboxWF.wf_reset r.wf⟩

theorem filter_rel {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, R a b → p a = q b) →
      List.Forall₂ R (l₁.filter p) (l₂.filter q)
  | [], [], .nil, _ => .nil
  | a :: l₁, b :: l₂, .cons hab hl, hpq => by
    simp only [List.filter_cons, hpq a b hab]
    cases q b
    · exact filter_rel hl hpq
    · exact .cons hab (filter_rel hl hpq)

theorem repr_remove {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb) :
    Option.Rel (fun (x : BitVec 64 × MailboxW) (y : FullVal × Mailbox) =>
      FullRepr h x.1 y.1 ∧ Repr h x.2 y.2) mbw.remove mb.remove := by
  have hp := r.peeked
  cases hb : mb.peeked with
  | none =>
    rw [hb] at hp
    unfold remove Mailbox.remove
    rw [hp, hb]; exact .none
  | some msg =>
    rw [hb] at hp
    have hf := find?_rel (p := fun m : MsgW => m.id == msg.id) (q := fun m : Message => m.id == msg.id)
      r.messages (fun a b hab => by rw [hab.1])
    rw [MailboxWF.find_peeked r.wf hb] at hf
    rcases rel_cases hf with ⟨-, hb'⟩ | ⟨x, y, ha, hb', hxy⟩
    · cases hb'
    · cases hb'
      have hwf := MailboxWF.wf_remove r.wf (v := msg.value)
        (mb' := { mb.reset with messages := mb.messages.filter (·.id != msg.id) })
        (by simp [Mailbox.remove, hb])
      unfold remove Mailbox.remove
      rw [hp, hb]
      simp [ha]
      refine ⟨hxy.2.2, ?_⟩
      exact ⟨filter_rel r.messages (fun a b hab => by simp [hab.1]), r.nextMessage,
        r.nextMarker, rfl, rfl, rfl, r.markers, rfl, hwf⟩

theorem repr_reserve {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb)
    (slots : Nat) :
    (mbw.reserve slots).1 = (mb.reserve slots).1 ∧
      Repr h (mbw.reserve slots).2 (mb.reserve slots).2 := by
  refine ⟨r.nextMarker, r.messages, r.nextMessage, by simp [reserve, Mailbox.reserve, r.nextMarker],
    r.priorityCursor, r.ordinaryCursor, r.peeked, ?_, r.since, MailboxWF.wf_reserve r.wf slots⟩
  simp [reserve, Mailbox.reserve, r.markers, r.nextMarker, r.nextMessage]

theorem repr_bind {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb)
    (id : Nat) (ref : EntityId) : Repr h (mbw.bind id ref) (mb.bind id ref) :=
  ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked,
    by simp [bind, Mailbox.bind, r.markers], r.since, MailboxWF.wf_bind r.wf id ref⟩

theorem repr_useMarker {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb)
    (ref : EntityId) : Repr h (mbw.useMarker ref) (mb.useMarker ref) := by
  have hwf := MailboxWF.wf_useMarker r.wf ref
  unfold useMarker
  unfold Mailbox.useMarker at hwf ⊢
  rw [r.markers]
  revert hwf
  cases mb.markers.find? (fun x => x.reference == some ref) with
  | none => intro _; exact r
  | some marker => intro hwf; exact ⟨r.messages, r.nextMessage, r.nextMarker, rfl, rfl, rfl, rfl, rfl, hwf⟩

theorem repr_clearMarker {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : Repr h mbw mb)
    (ref : EntityId) : Repr h (mbw.clearMarker ref) (mb.clearMarker ref) :=
  ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked,
    by simp [clearMarker, Mailbox.clearMarker, r.markers], r.since, MailboxWF.wf_clearMarker r.wf ref⟩

/-- `Repr` survives a growth of the heap view (`FullRepr` is monotone). -/
theorem Repr.mono {h h' : HeapView} (hle : h.Le h') {mbw : MailboxW} {mb : Mailbox}
    (r : Repr h mbw mb) : Repr h' mbw mb :=
  ⟨r.messages.imp (fun _ _ hab => ⟨hab.1, hab.2.1, FullRepr.mono hle hab.2.2⟩), r.nextMessage,
    r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers, r.since, r.wf⟩

end MailboxW

end BeamcProofs.Sim
