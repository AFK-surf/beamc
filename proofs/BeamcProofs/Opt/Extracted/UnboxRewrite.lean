import BeamcProofs.Opt.Extracted.UnboxKinds

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Specret (Blocks Instructions Values read_row open_row written_row)
open MergeBlocks (clone_instr clone_vals)
open BeamcCore.Opt.NothrowProofs (resize_ok resize_new_val)

theorem singleton_layout {id : ssa.ValId} {out : Values} (run : opt.unbox.singleton id = ok out) :
    out.val = [id] := by
  obtain ⟨new, built, contents⟩ := resize_ok ssa.ValId.Insts.CoreCloneClone
    (alloc.vec.Vec.with_capacity ssa.ValId 1#usize) 1#usize id rfl
  have same := Result.ok_injective (run.symm.trans built)
  cases same
  exact contents

def IsPhi (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (source : ssa.ValId) : Prop :=
  UScalar.cast .Usize source < n ∧
  opt.util.BitSet.contains cf (UScalar.cast .Usize source) = ok true ∧ kinds.val[source.val]? = some .Param

inductive Parameter (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow : Values) (source : ssa.ValId) :
    ssa.ValId → List ssa.SsaInstr → Prop where
  | keep : ¬ IsPhi n kinds cf source → Parameter n kinds cf shadow source source []
  | replace {raw : ssa.ValId} {dsts args : Values} :
      IsPhi n kinds cf source → shadow.val[source.val]? = some raw →
      dsts.val = [source] → args.val = [raw] →
      Parameter n kinds cf shadow source raw [.Prim dsts .FloatBox args none]

private theorem parameter_row {n i j : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow old before after : Values}
    {initial count : U32} {code boxes : Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop0.body n kinds cf shadow old initial code before i =
      ok (.cont (count, boxes, after, j))) :
    j.val = i.val + 1 ∧ ∃ src raw emitted, old.val[i.val]? = some src ∧
      Parameter n kinds cf shadow src raw emitted ∧ after.val = before.val ++ [raw] ∧ boxes.val = code.val ++ emitted := by
  simp only [opt.unbox.unbox_floats_loop2_loop0.body, lift, bind_ok] at run
  split at run
  · obtain ⟨src, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, next, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ next, src, ?_⟩
    have keep (ineligible : ¬ IsPhi n kinds cf src) {pushed : Values}
        (saved : alloc.vec.Vec.push before src = ok pushed)
        (done : ok (initial, code, pushed) = ok (count, boxes, after)) :
        ∃ raw emitted, old.val[i.val]? = some src ∧ Parameter n kinds cf shadow src raw emitted ∧
          after.val = before.val ++ [raw] ∧ boxes.val = code.val ++ emitted := by
      cases Result.ok_injective done
      exact ⟨src, [], read_row read, .keep ineligible, push_ok _ _ _ saved, (List.append_nil _).symm⟩
    split at edit
    · rename_i inside
      obtain ⟨member, checked, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases member <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
      · obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
        exact keep (fun phi => by rw [IsPhi, checked] at phi; cases Result.ok_injective phi.2.1) pushed edit
      · obtain ⟨kind, looked, edit⟩ := (bind_eq_ok _ _ _).mp edit
        rw [kind_param_eq, bind_ok] at edit
        cases kind <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
        all_goals try solve
          | obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
            exact keep (fun phi => by
              have found := read_row looked
              rw [cast_usize, phi.2.2] at found
              cases found) pushed edit
        obtain ⟨raw, shadowRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, dst, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, arg, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases Result.ok_injective edit
        exact ⟨raw, _, read_row read, .replace ⟨inside, checked, by simpa only [cast_usize] using read_row looked⟩
          (by simpa only [cast_usize] using read_row shadowRead) (singleton_layout dst) (singleton_layout arg),
          push_ok _ _ _ pushed, push_ok _ _ _ emitted⟩
    · rename_i outside
      obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      exact keep (fun phi => outside phi.1) pushed edit
  · cases Result.ok_injective run

inductive Parameters (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow old : Values) :
    Nat → List ssa.ValId → List ssa.SsaInstr → Prop where
  | initial : Parameters n kinds cf shadow old 0 [] []
  | append {i params code src raw emitted} : Parameters n kinds cf shadow old i params code →
      old.val[i]? = some src → Parameter n kinds cf shadow src raw emitted →
      Parameters n kinds cf shadow old (i + 1) (params ++ [raw]) (code ++ emitted)

theorem rewrite_parameters {n capacity : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow old params : Values} {count count' : U32} {boxes : Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop0 n kinds cf shadow count
      (alloc.vec.Vec.with_capacity ssa.SsaInstr capacity) old (alloc.vec.Vec.with_capacity ssa.ValId old.len) 0#usize =
      ok (count', boxes, params)) :
    Parameters n kinds cf shadow old old.val.length params.val boxes.val := by
  unfold opt.unbox.unbox_floats_loop2_loop0 at run
  refine loop_partial _ (fun (_, code, params, i) =>
      i.val ≤ old.val.length ∧ Parameters n kinds cf shadow old i.val params.val code.val)
    (fun (_, code, params) => Parameters n kinds cf shadow old old.val.length params.val code.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨counter, code, args, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.unbox_floats_loop2_loop0.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = old.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨_, nextCode, nextArgs, j⟩ step
    obtain ⟨inc, _, _, _, read, chosen, written, emitted⟩ := parameter_row step
    have inside := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨by omega, ?_⟩
    rw [inc, written, emitted]
    exact .append prior read chosen

/-- The production instruction scan always copies the old operation.
A certainly-float literal definition can add a raw-bit constant after it. -/
inductive Instruction (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow : Values)
    (source : ssa.SsaInstr) : List ssa.SsaInstr → Prop where
  | copied : Instruction n kinds cf shadow source [source]
  | literal {result raw bits} {defs : Values} :
      opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) = ok defs →
      defs.len = 1#usize → defs.val[0]? = some result →
      UScalar.cast .Usize result < n → opt.util.BitSet.contains cf (UScalar.cast .Usize result) = ok true →
      kinds.val[result.val]? = some (.Lit bits) → shadow.val[result.val]? = some raw →
      Instruction n kinds cf shadow source [source, .ConstFloatBits raw bits]

private theorem instruction_row {n i j : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow : Values}
    {old before after : Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop1.body n kinds cf shadow old before i = ok (.cont (after, j))) :
    j.val = i.val + 1 ∧ ∃ source emitted, old.val[i.val]? = some source ∧
      Instruction n kinds cf shadow source emitted ∧ after.val = before.val ++ emitted := by
  simp only [opt.unbox.unbox_floats_loop2_loop1.body, clone_instr, lift, bind_ok] at run
  split at run
  · obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨copied, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, source, ?_⟩
    have keep (same : ok copied = ok after) :
        ∃ emitted, old.val[i.val]? = some source ∧ Instruction n kinds cf shadow source emitted ∧
          after.val = before.val ++ emitted := by
      cases Result.ok_injective same
      exact ⟨[source], read_row read, .copied, push_ok _ _ _ pushed⟩
    split at edit
    · rename_i one
      obtain ⟨result, indexed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      split at edit
      · rename_i bounded
        obtain ⟨known, member, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases known <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
        · exact keep edit
        obtain ⟨kind, classified, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases kind
        all_goals try solve | exact keep edit
        obtain ⟨raw, shadowRead, emitted⟩ := (bind_eq_ok _ _ _).mp edit
        refine ⟨_, read_row read, .literal defined one (read_row indexed) bounded member
          (by simpa only [cast_usize] using read_row classified)
          (by simpa only [cast_usize] using read_row shadowRead), ?_⟩
        rw [push_ok _ _ _ emitted, push_ok _ _ _ pushed, List.append_assoc]
        rfl
      · exact keep edit
    · exact keep edit
  · cases Result.ok_injective run

inductive InstructionsRewritten (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow : Values)
    (old : Instructions) (boxes : List ssa.SsaInstr) : Nat → List ssa.SsaInstr → Prop where
  | initial : InstructionsRewritten n kinds cf shadow old boxes 0 boxes
  | append {i out source emitted} : InstructionsRewritten n kinds cf shadow old boxes i out →
      old.val[i]? = some source → Instruction n kinds cf shadow source emitted →
      InstructionsRewritten n kinds cf shadow old boxes (i + 1) (out ++ emitted)

theorem rewrite_instructions {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow : Values}
    {old boxes out : Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop1 n kinds cf shadow old boxes 0#usize = ok out) :
    InstructionsRewritten n kinds cf shadow old boxes.val old.val.length out.val := by
  unfold opt.unbox.unbox_floats_loop2_loop1 at run
  refine loop_partial _ (fun (code, i) => i.val ≤ old.val.length ∧
      InstructionsRewritten n kinds cf shadow old boxes.val i.val code.val)
    (fun code => InstructionsRewritten n kinds cf shadow old boxes.val old.val.length code.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨code, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.unbox_floats_loop2_loop1.body, clone_instr, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = old.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨next, j⟩ step
    obtain ⟨inc, _, _, read, shape, written⟩ := instruction_row step
    have inside := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨by omega, ?_⟩
    rw [inc, written]
    exact .append prior read shape

/-- All arithmetic and other original rows occur in the output in order,
including their complete operands and side exits. -/
theorem InstructionsRewritten.retains {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow : Values}
    {old : Instructions} {boxes out : List ssa.SsaInstr} {i : Nat}
    (run : InstructionsRewritten n kinds cf shadow old boxes i out) :
    List.Sublist (old.val.take i) out := by
  induction run with
  | initial => exact List.nil_sublist _
  | @append i out source emitted _ read shape ih =>
    rw [List.take_add_one, read]
    change List.Sublist (old.val.take i ++ [source]) (out ++ emitted)
    apply List.Sublist.append ih
    cases shape
    · exact List.Sublist.refl _
    · exact List.Sublist.cons_cons _ (.cons _ .slnil)

end BeamcProofs.Opt.Extracted.Unbox
