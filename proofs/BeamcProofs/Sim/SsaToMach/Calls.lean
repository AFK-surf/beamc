/- Calls save caller locations, returns write result locations, and throws search saved handlers. -/
import BeamcProofs.Sim.SsaToMach.Bind
import BeamcProofs.Abi

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec

theorem enter_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (f : Ssa.FuncId) (vs : List Val)
    (r : Option (List Ssa.ValId × Option Ssa.BlockId))
    (h : EffectOK p a (SsaPoint s) (.ok (.call f vs r))) :
    Matches p a (sourceEnter p s f vs r)
      (enter (lower p a.place) m f vs (r.map fun (ds, exc) => (ds.map (a.place s.func), exc))) := by
  unfold sourceEnter enter
  cases hb : Ssa.blockOf p f 0 with
  | none => exact .stuck _
  | some blk =>
    simp only [Option.bind_some]
    cases he : Ssa.setVs (fun _ => none) blk.params vs with
    | none => exact .stuck _
    | some env =>
      obtain ⟨bank, hw, hagree⟩ := write_agrees (pt := ⟨f, 0, 0⟩)
        (bank := fun _ => none) he (fun _ _ _ => rfl) (h.1 blk hb)
      simp only [lower, hb, Option.map_some, Option.bind_some, hw]
      cases r with
      | none => exact .next ⟨rfl, hagree, hR.stack, hR.reds⟩
      | some r =>
        obtain ⟨ds, exc⟩ := r
        obtain ⟨hsafe, hsaved⟩ := h.2 ds exc rfl
        exact .next ⟨rfl, hagree,
          .cons ⟨congrArg Point.next hR.point, rfl, rfl, hsafe, fun x hx => hR.live x (hsaved x hx)⟩ hR.stack,
          hR.reds⟩

theorem leave_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (vs : List Val) : Matches p a (sourceLeave s vs) (leave m vs) := by
  unfold sourceLeave leave
  have hstack := hR.stack
  generalize hs : s.stack = ss at hstack ⊢
  generalize hm : m.stack = ms at hstack ⊢
  cases hstack with
  | nil =>
    cases vs with
    | nil => exact .stuck _
    | cons v vs =>
      cases vs with
      | nil => exact .done _
      | cons => exact .stuck _
  | @cons f fr fs frs hframe hrest =>
    simp only
    cases he : Ssa.setVs f.env f.dsts vs with
    | none => exact .stuck _
    | some env =>
      obtain ⟨bank, hw, hh⟩ := write_agrees (pt := FramePoint f) he
        (fun x hx hn => hframe.saved x (Or.inl ⟨hx, hn⟩)) hframe.safe.1
      change writeMany fr.bank (f.dsts.map (a.place f.func)) vs = some bank at hw
      rw [hframe.dsts, hw]
      exact .next ⟨hframe.point, hh, hrest, hR.reds⟩

private theorem unwind_correct_go (p : Ssa.Program) (a : Layout) (s : Ssa.State) (reds : Nat)
    (hr : reds = s.reds) (cls : ExcClass) (v : Val)
    {fs : List Ssa.Frame} {frs : List Frame} (hs : StackRel p a fs frs) :
    Matches p a (Ssa.propagate.go p s cls v fs) (unwind (lower p a.place) reds cls v frs) := by
  induction hs with
  | nil => exact .done _
  | @cons f fr fs frs hframe hrest ih =>
    rw [Ssa.propagate.go, unwind, hframe.exc]
    cases hx : f.exc with
    | none => exact ih
    | some b =>
      have hf : fr.resume.func = f.func := congrArg Point.func hframe.point
      exact jump_correct hf hr hrest b [.atom cls.code, v] false
        (fun blk hblk x hx' hn => hframe.saved x (Or.inr ⟨b, blk, hx, hblk, hx', hn⟩))
        (fun blk hblk => hframe.safe.2 b blk hx hblk)

theorem unwind_correct {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (cls : ExcClass) (v : Val) :
    Matches p a (Ssa.propagate p s cls v) (unwind (lower p a.place) m.redsLeft cls v m.stack) :=
  unwind_correct_go p a s m.redsLeft hR.reds cls v hR.stack


open beamc_core in
/-- Read from the inline x register array or the overflow array, using the
same index split as the x-entry ABI. -/
def readXArgument {α : Type} (inline extra : List α) (i : Nat) : Option α :=
  if i < abi.CTX_X_REG_COUNT.val then inline[i]?
  else extra[i - abi.CTX_X_REG_COUNT.val]?

open beamc_core in
theorem read_packed_x_argument {α : Type} (args : List α) (i : Nat) :
    readXArgument (args.take abi.CTX_X_REG_COUNT.val) (args.drop abi.CTX_X_REG_COUNT.val) i = args[i]? := by
  unfold readXArgument
  split
  · rename_i h
    exact List.getElem?_take_of_lt h
  · rename_i h
    rw [List.getElem?_drop, show abi.CTX_X_REG_COUNT.val + (i - abi.CTX_X_REG_COUNT.val) = i by omega]

open beamc_core in
theorem packed_x_extra_capacity {α : Type} (args : List α)
    (h : args.length ≤ abi.CTX_X_MAX_ARGS.val) :
    (args.drop abi.CTX_X_REG_COUNT.val).length ≤ 240 := by
  simp only [abi.CTX_X_MAX_ARGS] at h
  rw [List.length_drop, abi.CTX_X_REG_COUNT]
  change args.length ≤ 256 at h
  change args.length - 16 ≤ 240
  omega

open beamc_core in
/-- Both direct calls and tail calls consume the argument order reconstructed
from the inline and extra arrays. The continuation option selects whether to
preserve the caller bank or reuse the current activation. -/
theorem enter_packed_x_arguments {p : Ssa.Program} {a : Layout} {s : Ssa.State} {m : State}
    (hR : Rel p a s m) (f : Ssa.FuncId) (vs : List Val)
    (r : Option (List Ssa.ValId × Option Ssa.BlockId))
    (h : EffectOK p a (SsaPoint s) (.ok (.call f vs r))) :
    Matches p a (sourceEnter p s f vs r)
      (enter (lower p a.place) m f
        (vs.take abi.CTX_X_REG_COUNT.val ++ vs.drop abi.CTX_X_REG_COUNT.val)
        (r.map fun (ds, exc) => (ds.map (a.place s.func), exc))) := by
  rw [List.take_append_drop]
  exact enter_correct hR f vs r h

open beamc_core in
/-- The ABI exception sentinel cannot be returned as a successfully encoded
small integer, even if the result register is shared. -/
theorem small_return_distinct_from_exception {v : Aeneas.Std.I64} {word : Aeneas.Std.U64}
    (h : abi.encode_small v = .ok (some word)) : word ≠ abi.TERM_THE_NON_VALUE := by
  intro hw
  have ht := (BeamcProofs.Abi.encode_small_roundtrip v word h).1
  rw [hw] at ht
  revert ht
  simp only [BeamcProofs.Abi.isSmall, abi.TERM_THE_NON_VALUE, abi.TAG_SMALL_MASK, abi.TAG_SMALL]
  decide

end BeamcProofs.Sim.SsaToMach
