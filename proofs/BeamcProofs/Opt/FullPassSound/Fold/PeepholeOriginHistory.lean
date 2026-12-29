import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginTable
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperand
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeChunks
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok)

/-- The target instruction that installed a particular production origin. -/
inductive EmittedOrigin (lits : Slice ssa.LitNode) :
    ssa.ValId → opt.fold.Origin → ssa.SsaInstr → Prop where
  | small (dst : ssa.ValId) (n : I64) : EmittedOrigin lits dst (.SmallTerm n) (.ConstSmall dst n)
  | boxed (dst src : ssa.ValId) : EmittedOrigin lits dst (.Boxed src) (.BoxI64 dst src)
  | unboxed (dst src : ssa.ValId) (fail : ssa.BlockId) :
      EmittedOrigin lits dst (.Unboxed src) (.UnboxI64 dst src fail)
  | tuple (dst : ssa.ValId) (members : alloc.vec.Vec ssa.ValId) (stackAlloc : Bool) :
      EmittedOrigin lits dst (.Tuple members) (.MakeTuple dst members stackAlloc)
  | cons (dst head tail : ssa.ValId) :
      EmittedOrigin lits dst (.Cons head tail) (.MakeCons dst head tail)
  | floatBox (dst src : ssa.ValId) (dsts args : alloc.vec.Vec ssa.ValId) :
      dsts.val = [dst] → args.val = [src] →
      EmittedOrigin lits dst (.FloatBoxed src) (.Prim dsts .FloatBox args none)
  | floatUnbox (dst src : ssa.ValId) (dsts args : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) :
      dsts.val = [dst] → args.val = [src] →
      EmittedOrigin lits dst (.FloatUnboxed src) (.Prim dsts .FloatUnbox args fail)
  | floatLiteral (dst : ssa.ValId) (id : U32) (bits : U64) :
      lits.val[id.val]? = some (.FloatBits bits) →
      EmittedOrigin lits dst (.FloatLit bits) (.ConstLiteral dst id)
  | floatConst (dst : ssa.ValId) (bits : U64) :
      EmittedOrigin lits dst (.FloatConst bits) (.ConstFloatBits dst bits)

def originAt (origins : alloc.vec.Vec opt.fold.Origin) (id : ssa.ValId) : opt.fold.Origin :=
  origins.val[id.val]?.getD .Unknown

private def KeepsOrigins (before after : alloc.vec.Vec opt.fold.Origin) : Prop :=
  ∀ id, originAt after id ≠ .Unknown → originAt after id = originAt before id

private theorem KeepsOrigins.refl (origins : alloc.vec.Vec opt.fold.Origin) : KeepsOrigins origins origins :=
  fun _ _ => rfl

private theorem KeepsOrigins.trans {a b c : alloc.vec.Vec opt.fold.Origin}
    (first : KeepsOrigins a b) (second : KeepsOrigins b c) : KeepsOrigins a c := by
  intro id found
  have same := second id found
  exact same.trans (first id (same ▸ found))

private theorem KeepsOrigins.clear {before after : alloc.vec.Vec opt.fold.Origin} {dst : ssa.ValId}
    (cleared : opt.fold.set_origin before dst .Unknown = ok after) : KeepsOrigins before after := by
  intro id found
  have read := peephole_origin_set cleared id.val
  by_cases same : id.val = dst.val
  · rw [ite_eq_left same] at read
    exact (found read).elim
  · exact read.trans (ite_eq_right same)

private theorem integer_operand_preserves_origins {f updated : ssa.SsaFunction} {before after : opt.facts.Facts}
    {fi : Usize} {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {out emitted : alloc.vec.Vec ssa.SsaInstr} {src : ssa.ValId} {raw : Option ssa.ValId}
    (run : opt.fold.int_operand f before fi origins out src = ok (raw, updated, after, recorded, emitted)) :
    KeepsOrigins origins recorded := by
  cases peephole_integer_operand run with
  | boxed => exact .refl _
  | unavailable => exact .refl _
  | constant _ _ _ cleared => exact .clear cleared

/-- Only an originally boxed small-integer literal installs this origin. -/
private def SmallOriginInstall (f : ssa.SsaFunction) (instruction : ssa.SsaInstr)
    (dst : ssa.ValId) : opt.fold.Origin → Prop
  | .SmallTerm number => instruction = .ConstSmall dst number ∧ f.val_types.val[dst.val]? = some .Term
  | _ => True

private theorem small_origin_type {f : ssa.SsaFunction} {dst : ssa.ValId} {ty : ssa.ValType}
    (queried : opt.fold.ty f dst = ok ty)
    (guard : decide (ty.read_discriminant = ssa.ValType.Term.read_discriminant) = true) :
    f.val_types.val[dst.val]? = some .Term := by
  have term : ty = .Term := by
    cases ty <;> simp_all [ssa.ValType.read_discriminant]
  subst ty
  simp only [opt.fold.ty, lift, bind_ok] at queried
  simpa only [cast_usize] using vector_index.mp queried

private theorem small_substitution_source {aliases : Slice ssa.ValId} {instruction : ssa.SsaInstr}
    {id : ssa.ValId} {number : I64}
    (substituted : opt.ir.instr_subst_uses instruction aliases = ok (.ConstSmall id number)) :
    instruction = .ConstSmall id number := by
  cases instruction <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at substituted
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at substituted
  all_goals
    repeat' first
      | obtain ⟨_, _, substituted⟩ := substituted
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at substituted
        rw [bind_eq_ok] at substituted
    cases Result.ok_injective substituted
  case ConstSmall => rfl

private theorem origin_replacement {initial before after : alloc.vec.Vec opt.fold.Origin}
    {dst : ssa.ValId} {entry : opt.fold.Origin} {lits : Slice ssa.LitNode} {instruction : ssa.SsaInstr}
    (earlier : KeepsOrigins initial before)
    (assigned : opt.fold.set_origin before dst entry = ok after)
    {valid : ssa.ValId → opt.fold.Origin → Prop}
    (emitted : EmittedOrigin lits dst entry instruction) (typed : valid dst entry) :
    ∀ id, originAt after id ≠ .Unknown → originAt after id = originAt initial id ∨
      EmittedOrigin lits id (originAt after id) instruction ∧ valid id (originAt after id) := by
  intro id live
  have read := peephole_origin_set assigned id.val
  by_cases same : id.val = dst.val
  · cases UScalar.eq_of_val_eq same
    have atDest : originAt after dst = entry := read.trans (ite_eq_left rfl)
    exact .inr (atDest.symm ▸ ⟨emitted, typed⟩)
  · have kept : originAt after id = originAt before id := read.trans (ite_eq_right same)
    exact .inl (kept.trans (earlier id (kept ▸ live)))

private theorem singleton_read {items : alloc.vec.Vec ssa.ValId} {id : ssa.ValId}
    (length : items.len = 1#usize)
    (atZero : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) items 0#usize = ok id) :
    items.val = [id] := by
  have one : items.val.length = 1 := congrArg UScalar.val length
  have stored := vector_index.mp atZero
  cases contents : items.val with
  | nil => simp [contents] at one
  | cons head rest =>
    have tailLength : rest.length = 0 := by simpa [contents] using one
    cases List.length_eq_zero_iff.mp tailLength
    simpa [contents] using stored

private theorem float_literal_read {lits : Slice ssa.LitNode} {id : U32} {bits : U64}
    (atId : lits[UScalar.cast .Usize id]? = some (.FloatBits bits)) :
    lits.val[id.val]? = some (.FloatBits bits) := by
  simpa only [Slice.getElem?_Usize_eq, cast_usize] using atId

private theorem kept_origin {lits : Slice ssa.LitNode} {opcode : ssa.SsaInstr}
    {midCode : alloc.vec.Vec ssa.SsaInstr} {keep : Bool}
    {before after : alloc.vec.Vec opt.fold.Origin} {valid : ssa.ValId → opt.fold.Origin → Prop}
    (preserved : KeepsOrigins before after) :
    ∀ id, originAt after id ≠ .Unknown → originAt after id = originAt before id ∨
      keep = true ∧ (∃ inst, (inst = opcode ∨ inst ∈ midCode.val) ∧
        EmittedOrigin lits id (originAt after id) inst) ∧ valid id (originAt after id) :=
  fun id live => .inl (preserved id live)

private theorem emitted_origin {lits : Slice ssa.LitNode} {instruction : ssa.SsaInstr}
    {midCode : alloc.vec.Vec ssa.SsaInstr}
    {dst : ssa.ValId} {entry : opt.fold.Origin} {initial before after : alloc.vec.Vec opt.fold.Origin}
    (earlier : KeepsOrigins initial before)
    (assigned : opt.fold.set_origin before dst entry = ok after)
    {valid : ssa.ValId → opt.fold.Origin → Prop}
    (emitted : EmittedOrigin lits dst entry instruction) (typed : valid dst entry) :
    ∀ id, originAt after id ≠ .Unknown → originAt after id = originAt initial id ∨
      true = true ∧ (∃ inst, (inst = instruction ∨ inst ∈ midCode.val) ∧
        EmittedOrigin lits id (originAt after id) inst) ∧ valid id (originAt after id) := by
  intro id live
  exact (origin_replacement earlier assigned emitted typed id live).imp_right
    (fun origin => ⟨rfl, ⟨instruction, .inl rfl, origin.1⟩, origin.2⟩)

private theorem emitted_prefix_origin {lits : Slice ssa.LitNode} {opcode inst : ssa.SsaInstr}
    {midCode : alloc.vec.Vec ssa.SsaInstr}
    {dst : ssa.ValId} {entry : opt.fold.Origin} {initial before after : alloc.vec.Vec opt.fold.Origin}
    (earlier : KeepsOrigins initial before)
    (assigned : opt.fold.set_origin before dst entry = ok after)
    {valid : ssa.ValId → opt.fold.Origin → Prop}
    (inMid : inst ∈ midCode.val)
    (emitted : EmittedOrigin lits dst entry inst) (typed : valid dst entry) :
    ∀ id, originAt after id ≠ .Unknown → originAt after id = originAt initial id ∨
      true = true ∧ (∃ inst', (inst' = opcode ∨ inst' ∈ midCode.val) ∧
        EmittedOrigin lits id (originAt after id) inst') ∧ valid id (originAt after id) := by
  intro id live
  exact (origin_replacement earlier assigned emitted typed id live).imp_right
    (fun origin => ⟨rfl, ⟨inst, .inr inMid, origin.1⟩, origin.2⟩)

attribute [local irreducible] Result.ok

open Lean Meta Elab Tactic in
local elab "expose_ok " equation:ident : tactic => withMainContext do
  let proof ← getFVarId equation
  let type ← proof.getType
  let some lhs := type.getAppArgs[1]? | throwError "Expected a result equation"
  let reduced ← whnf lhs
  unless reduced.getAppFn.isConstOf ``Result.ok do throwError "Expected a successful result"
  unless lhs == reduced do
    let unfolded ← mkEq reduced type.getAppArgs[2]!
    replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq proof unfolded]

private theorem floatUnbox_stripped_vecs {facts : opt.facts.Facts} {fi : Usize}
    {dsts args : alloc.vec.Vec ssa.ValId} {src : ssa.ValId} {exit : Option ssa.BlockId}
    {out : alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Option ssa.BlockId}
    (h : (if core.option.Option.is_some exit = true then do
        let tf ← facts.val fi src
        let safe ← witness.ValFact.Insts.CoreCmpPartialEqValFact.eq tf witness.ValFact.Float
        if safe = true then do
          let v4 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
          let v5 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone args
          ok (v4, v5, none)
        else ok (dsts, args, exit)
      else ok (dsts, args, exit)) = ok out) :
    out.1 = dsts ∧ out.2.1 = args := by
  split at h
  · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨safe, _, h⟩ := h
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨v4, hv4, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨v5, hv5, h⟩ := h
      rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)] at hv4 hv5
      cases Result.ok_injective hv4; cases Result.ok_injective hv5
      cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem floatArith_origins {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi : Usize}
    {lits : Slice ssa.LitNode} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.FloatOp}
    {exit : Option ssa.BlockId} {origins : alloc.vec.Vec opt.fold.Origin}
    {out : alloc.vec.Vec ssa.SsaInstr}
    {res : ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId × ssa.FloatOp ×
      alloc.vec.Vec ssa.ValId × Option ssa.BlockId × alloc.vec.Vec ssa.SsaInstr ×
      alloc.vec.Vec opt.fold.Origin}
    (h : (match op with
      | ssa.FloatOp.Add => ok (f, facts, dsts, ssa.FloatOp.Add, args, exit, out, origins)
      | ssa.FloatOp.Sub => ok (f, facts, dsts, ssa.FloatOp.Sub, args, exit, out, origins)
      | ssa.FloatOp.Mul => ok (f, facts, dsts, ssa.FloatOp.Mul, args, exit, out, origins)
      | ssa.FloatOp.Div =>
        if dsts.len = 1#usize then
          if args.len = 2#usize then do
            let vi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 1#usize
            let o2 ← opt.fold.origin origins.deref vi
            match o2 with
            | opt.fold.Origin.Unknown => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.Boxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.SmallTerm _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.Unboxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.Tuple _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.Cons _ _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.FloatBoxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.FloatUnboxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.FloatLit _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
            | opt.fold.Origin.FloatConst bits => do
              let i2 ← bits >>> 52#i32
              let exp ← lift (i2 &&& 2047#u64)
              let i3 ← 1#u64 <<< 52#i32
              let i4 ← i3 - 1#u64
              let mant ← lift (bits &&& i4)
              if mant = 0#u64 then
                if exp ≥ 1#u64 then do
                  let (sf1, f3, v4, fo2, v5, v6, v7) ←
                    if exp ≤ 2045#u64 then do
                      let i5 ← 1#u64 <<< 63#i32
                      let i6 ← lift (bits &&& i5)
                      let i7 ← 2046#u64 - exp
                      let i8 ← i7 <<< 52#i32
                      let recip ← lift (i6 ||| i8)
                      let (rc, f4, fx2) ← opt.rewrite.new_val f facts fi ssa.ValType.F64 witness.ValFact.Float
                      let out2 ← out.push (ssa.SsaInstr.ConstFloatBits rc recip)
                      let o3 ← opt.fold.set_origin origins rc (opt.fold.Origin.FloatConst recip)
                      let vi1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 0#usize
                      let nargs1 ← (alloc.vec.Vec.with_capacity ssa.ValId 2#usize).push vi1
                      let nargs2 ← nargs1.push rc
                      let v8 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
                      ok (f4, fx2, v8, ssa.FloatOp.Mul, nargs2, out2, o3)
                    else ok (f, facts, dsts, ssa.FloatOp.Div, args, out, origins)
                  ok (sf1, f3, v4, fo2, v5, exit, v6, v7)
                else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
              else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
          else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
        else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, out, origins)
      | ssa.FloatOp.Neg => ok (f, facts, dsts, ssa.FloatOp.Neg, args, exit, out, origins)
      | ssa.FloatOp.Sqrt => ok (f, facts, dsts, ssa.FloatOp.Sqrt, args, exit, out, origins)) = ok res) :
    ∀ id, originAt res.2.2.2.2.2.2.2 id ≠ .Unknown →
      originAt res.2.2.2.2.2.2.2 id = originAt origins id ∨
      ∃ inst bits, inst ∈ res.2.2.2.2.2.2.1.val ∧
        originAt res.2.2.2.2.2.2.2 id = .FloatConst bits ∧
        EmittedOrigin lits id (originAt res.2.2.2.2.2.2.2 id) inst := by
  cases op <;> try (cases Result.ok_injective h; exact fun _ _ => .inl rfl)
  dsimp only at h
  split at h
  · split at h
    · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o2, _, h⟩ := h
      cases o2 <;> try (cases Result.ok_injective h; exact fun _ _ => .inl rfl)
      dsimp only at h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      split at h
      · split at h
        · rw [bind_eq_ok] at h; obtain ⟨⟨sf1, f3, v4, fo2, v5, v6, v7⟩, hinner, h⟩ := h
          cases Result.ok_injective h
          split at hinner
          · rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨recip, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨⟨rc, f4, fx2⟩, _, hinner⟩ := hinner
            change Std.bind (out.push _) _ = _ at hinner
            rw [bind_eq_ok] at hinner; obtain ⟨out2, hout2, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨o3, ho3, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨_, _, hinner⟩ := hinner
            cases Result.ok_injective hinner
            have hmem : ssa.SsaInstr.ConstFloatBits rc recip ∈ v6.val := by
              rw [push_ok _ _ _ hout2]; exact List.mem_append_right _ List.mem_cons_self
            intro id live
            exact (origin_replacement (.refl _) ho3 (.floatConst rc recip)
              (valid := fun _ o => ∃ b, o = .FloatConst b) ⟨recip, rfl⟩ id live).imp_right
              (fun ⟨hem, b, hb⟩ => ⟨_, b, hmem, hb, hem⟩)
          · cases Result.ok_injective hinner; exact fun _ _ => .inl rfl
        · cases Result.ok_injective h; exact fun _ _ => .inl rfl
      · cases Result.ok_injective h; exact fun _ _ => .inl rfl
    · cases Result.ok_injective h; exact fun _ _ => .inl rfl
  · cases Result.ok_injective h; exact fun _ _ => .inl rfl

set_option maxHeartbeats 1800000 in
/-- A non-unknown origin newly recorded by the real instruction scan
describes an instruction emitted in that same production call. -/
private theorem peephole_origin_install {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lits : Slice ssa.LitNode} {instruction : ssa.SsaInstr}
    {state recorded : opt.fold.PeepholeState} {out emitted : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.fold.peephole_instr f facts fi lits instruction state out = ok (updated, learned, recorded, emitted))
    (id : ssa.ValId) (live : originAt recorded.origins id ≠ .Unknown) :
    originAt recorded.origins id = originAt state.origins id ∨
      ∃ opcode, opcode ∈ emitted.val ∧ EmittedOrigin lits id (originAt recorded.origins id) opcode ∧
        SmallOriginInstall f instruction id (originAt recorded.origins id) := by
  unfold opt.fold.peephole_instr at run
  rw [bind_eq_ok] at run
  obtain ⟨rewritten, substituted, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨middle, midFacts, opcode, midCode, aliases, origins, keep⟩, prepared, run⟩ := run
  have tracked : ∀ id, originAt origins id ≠ .Unknown → originAt origins id = originAt state.origins id ∨
      keep = true ∧ (∃ inst, (inst = opcode ∨ inst ∈ midCode.val) ∧
        EmittedOrigin lits id (originAt origins id) inst) ∧
        SmallOriginInstall f rewritten id (originAt origins id) := by
    clear run live substituted
    cases rewritten
    case' Prim _ op _ exit =>
      cases op
      case' Cmp comparison => cases comparison <;> cases exit
      case' FloatBox => cases exit
    all_goals
      repeat' first
        | exact kept_origin (.refl _)
        | exact kept_origin (.trans (by assumption) (by assumption))
        | (refine emitted_origin ?_ (by assumption) ?_ ?_
           · first
             | exact .refl _
             | exact .trans (.trans (by assumption) (by assumption)) (by assumption)
           · first
             | solve_by_elim [EmittedOrigin.small, EmittedOrigin.boxed, EmittedOrigin.unboxed,
                 EmittedOrigin.tuple, EmittedOrigin.cons, EmittedOrigin.floatConst]
             | (apply EmittedOrigin.floatBox <;> exact singleton_read (by assumption) (by assumption))
             | (apply EmittedOrigin.floatUnbox <;> exact singleton_read (by assumption) (by assumption))
             | (apply EmittedOrigin.floatLiteral; exact float_literal_read (by assumption))
           · first
             | exact True.intro
             | exact ⟨rfl, small_origin_type (by assumption) (by assumption)⟩)
        | dsimp only at prepared
        | (expose_ok prepared; cases Result.ok_injective prepared; clear prepared)
        | (change Std.bind _ _ = _ at prepared
           rw [bind_eq_ok] at prepared
           obtain ⟨value, read, prepared⟩ := prepared
           try first
           | (expose_ok read; cases Result.ok_injective read; clear read)
           | (have preserved := KeepsOrigins.clear read; clear read)
           | (rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)] at read
              cases Result.ok_injective read
              clear read)
           | (have fields : Option ssa.ValId × ssa.SsaFunction × opt.facts.Facts ×
                alloc.vec.Vec opt.fold.Origin × alloc.vec.Vec ssa.SsaInstr := value
              clear fields
              rcases value with ⟨raw, fn, fx, createdOrigins, code⟩
              have preserved := integer_operand_preserves_origins read
              clear read
              cases raw)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.ValId × ssa.ValId × ssa.ValId ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, dst, lhs, rhs, code, origins'⟩
              expose_ok prepared
              cases Result.ok_injective prepared
              clear prepared
              have prepared := read
              clear read)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.SsaInstr ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, next, code, origins'⟩
              expose_ok prepared
              cases Result.ok_injective prepared
              clear prepared
              have prepared := read
              clear read)
           | (have fields : alloc.vec.Vec ssa.ValId × alloc.vec.Vec opt.fold.Origin × Bool := value
              clear fields
              rcases value with ⟨subst, origins', keep'⟩
              expose_ok prepared
              cases Result.ok_injective prepared
              clear prepared
              have prepared := read
              clear read)
           | (have fields : ssa.SsaInstr × alloc.vec.Vec ssa.ValId × alloc.vec.Vec opt.fold.Origin × Bool := value
              clear fields
              rcases value with ⟨code, subst, origins', keep'⟩
              expose_ok prepared
              cases Result.ok_injective prepared
              clear prepared
              have prepared := read
              clear read)
           | (have fields : alloc.vec.Vec opt.fold.Origin := value
              clear fields
              cases Result.ok_injective prepared
              clear prepared
              have prepared := read
              clear read))
        | split at prepared
    all_goals
      first
      | (have hstrip := floatUnbox_stripped_vecs (by assumption)
         rw [hstrip.1, hstrip.2]
         refine emitted_origin (.refl _) (by assumption) ?_ ?_
         · apply EmittedOrigin.floatUnbox <;> exact singleton_read (by assumption) (by assumption)
         · exact True.intro)
      | (have hfa := floatArith_origins (lits := lits) (by assumption)
         intro id' live'
         exact (hfa id' live').imp_right (fun ⟨inst, b, hmem, hb, hem⟩ => ⟨rfl, ⟨inst, .inr hmem, hem⟩, by
           rw [hb]; trivial⟩))
  cases keep
  · cases Result.ok_injective run
    exact (tracked id live).imp_right (fun impossible => Bool.noConfusion impossible.1)
  · change Std.bind (alloc.vec.Vec.push midCode opcode) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨newCode, pushed, run⟩ := run
    cases Result.ok_injective run
    refine (tracked id live).imp_right (fun ⟨_, ⟨inst, hinst, hem⟩, typed⟩ => ⟨inst, ?_, hem, ?_⟩)
    · rw [push_ok _ _ _ pushed]
      rcases hinst with rfl | hmem
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ hmem
    · generalize originAt origins id = stamp at typed ⊢
      cases stamp <;> try trivial
      obtain ⟨rfl, typed⟩ := typed
      exact ⟨small_substitution_source substituted, typed⟩

theorem peephole_emitted_origin {f updated : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lits : Slice ssa.LitNode} {instruction : ssa.SsaInstr}
    {state recorded : opt.fold.PeepholeState} {out emitted : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.fold.peephole_instr f facts fi lits instruction state out = ok (updated, learned, recorded, emitted))
    (id : ssa.ValId) (live : originAt recorded.origins id ≠ .Unknown) :
    originAt recorded.origins id = originAt state.origins id ∨
      ∃ opcode, opcode ∈ emitted.val ∧ EmittedOrigin lits id (originAt recorded.origins id) opcode :=
  (peephole_origin_install run id live).imp_right (fun ⟨opcode, member, origin, _⟩ => ⟨opcode, member, origin⟩)

private theorem preserved_slot_type {old new : List ssa.ValType} {id : ssa.ValId} {ty : ssa.ValType}
    (added : old <+: new) (typed : old[id.val]? = some ty) : new[id.val]? = some ty := by
  obtain ⟨tail, rfl⟩ := added
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp typed).1]

private theorem PeepholeRow.small_origin_source {literals fi original start initial cursor final}
    (scan : PeepholeRow literals fi original start initial cursor final)
    {id : ssa.ValId} {number : I64}
    (known : originAt final.origins.origins id = .SmallTerm number) :
    originAt initial.origins.origins id = .SmallTerm number ∨
      (∃ (column : Nat), original.val[column]? = some (ssa.SsaInstr.ConstSmall id number)) ∧
        final.fn.val_types.val[id.val]? = some .Term := by
  induction scan with
  | start => exact .inl known
  | @next i before after instruction earlier found ran ih =>
    have live : originAt after.origins.origins id ≠ .Unknown := by rw [known]; intro impossible; cases impossible
    have types := (peephole_instruction_frame ran).types
    rcases peephole_origin_install ran id live with same | ⟨_, _, _, installed⟩
    · rcases ih (same.symm.trans known) with initial | ⟨located, typed⟩
      · exact .inl initial
      · exact .inr ⟨located, preserved_slot_type types typed⟩
    · rw [known] at installed
      obtain ⟨rfl, typed⟩ := installed
      exact .inr ⟨⟨i.val, found⟩, preserved_slot_type types typed⟩

private theorem PeepholeBlockChange.small_origin_source {lits fi row before after}
    (changed : PeepholeBlockChange lits fi row before after)
    {id : ssa.ValId} {number : I64}
    (known : originAt after.origins.origins id = .SmallTerm number) :
    originAt before.origins.origins id = .SmallTerm number ∨
      (∃ (block : ssa.SsaBlock) (column : Nat), before.fn.blocks.val[row.val]? = some block ∧
        block.instrs.val[column]? = some (ssa.SsaInstr.ConstSmall id number)) ∧
      after.fn.val_types.val[id.val]? = some .Term := by
  cases changed with
  | @change old restored processed term located scan restoredAt substituted =>
    rcases scan.small_origin_source known with inherited | ⟨⟨column, found⟩, typed⟩
    · exact .inl inherited
    · exact .inr ⟨⟨old, column, by simpa only [cast_usize] using located, found⟩, typed⟩

/-- Every small integer origin observed in the row sweep was seeded by a
boxed literal in the original function. -/
theorem PeepholeBlocks.small_origin_source {lits fi cfg start initial cursor final}
    (scan : PeepholeBlocks lits fi cfg start initial cursor final) (unique : cfg.rpo.val.Nodup)
    {id : ssa.ValId} {number : I64}
    (known : originAt final.origins.origins id = .SmallTerm number) :
    originAt initial.origins.origins id = .SmallTerm number ∨
      (∃ (row : U32) (block : ssa.SsaBlock) (column : Nat), initial.fn.blocks.val[row.val]? = some block ∧
        block.instrs.val[column]? = some (ssa.SsaInstr.ConstSmall id number)) ∧
      final.fn.val_types.val[id.val]? = some .Term := by
  induction scan with
  | start => exact .inl known
  | @next index row before after earlier atRow changed ih =>
    rcases changed.small_origin_source known with inherited | ⟨⟨block, column, located, found⟩, typed⟩
    · rcases ih inherited with initial | ⟨source, typed⟩
      · exact .inl initial
      · exact .inr ⟨source, preserved_slot_type changed.frame.2.1 typed⟩
    · have untouched := earlier.unvisited_row (row := row) (by
        intro prior _ past atPrior
        have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atPrior).1
          (atPrior.trans atRow.symm)
        omega)
      have beforeAt : before.fn.blocks.val[row.val]? = some block := by
        simpa only [cast_usize] using located
      exact .inr ⟨⟨row, block, column, untouched.symm.trans beforeAt, found⟩, typed⟩

/-- A small-term origin read in the current cursor identifies an original
boxed literal, whether it was visited in this row or an earlier row. -/
theorem PeepholeRowEntry.small_origin_source {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock} {column : Nat}
    {id : ssa.ValId} {number : I64}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (visited : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (read : opt.fold.origin current.origins.origins.deref id = ok (.SmallTerm number)) :
    ∃ (originRow : U32) (originBlock : ssa.SsaBlock) (originColumn : Nat),
      run.original.blocks.val[originRow.val]? = some originBlock ∧
      originBlock.instrs.val[originColumn]? = some (ssa.SsaInstr.ConstSmall id number) ∧
      (∃ (types : List ssa.ValType), run.original.val_types.val <+: types ∧ types[id.val]? = some .Term) := by
  have observed : originAt current.origins.origins id = .SmallTerm number := by
    simpa only [originAt, BeamcProofs.Ssa.deref_val] using (peephole_origin_lookup read).symm
  obtain ⟨index, next, before, after, origins, old, atRank, atNext, oldAt, stateAt, earlier, changed, later⟩ := entry
  rcases visited.small_origin_source observed with inherited | ⟨⟨found, literal⟩, typed⟩
  · have atStart := congrArg PeepholeRowState.origins stateAt
    rw [atStart] at inherited
    have distinct := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
    rcases earlier.small_origin_source distinct inherited with impossible | ⟨⟨originRow, originBlock, originColumn,
        found, literal⟩, typed⟩
    · have invalid := (run.initial_origin_unknown id.val).symm.trans impossible
      cases invalid
    · exact ⟨originRow, originBlock, originColumn, found, literal, _, earlier.function_frame.2.1, typed⟩
  · have priorTypes : run.original.val_types.val <+: start.fn.val_types.val := by
      rw [stateAt]
      exact earlier.function_frame.2.1
    exact ⟨row, block, found, rowAt, literal, _, priorTypes.trans visited.instruction_frame.types, typed⟩

/-- At any cursor of the production row scan an origin was either already
present at entry or is backed by code in that row's output prefix. -/
theorem PeepholeRow.emitted_origin {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final)
    (id : ssa.ValId) (live : originAt final.origins.origins id ≠ .Unknown) :
    originAt final.origins.origins id = originAt initial.origins.origins id ∨
      ∃ opcode, opcode ∈ final.output.val ∧ EmittedOrigin literals id (originAt final.origins.origins id) opcode := by
  induction sweep with
  | start => exact .inl rfl
  | @next i before after instruction earlier read step ih =>
    rcases peephole_emitted_origin step id live with same | found
    · rw [same]
      have includes := (peephole_instruction_frame step).instructions.sublist
      exact (ih (same ▸ live)).imp_right (fun ⟨opcode, member, origin⟩ => ⟨opcode, includes.subset member, origin⟩)
    · exact .inr found

private theorem PeepholeBlockChange.emitted_origin {lits fi row before after}
    (changed : PeepholeBlockChange lits fi row before after)
    (id : ssa.ValId) (live : originAt after.origins.origins id ≠ .Unknown) :
    originAt after.origins.origins id = originAt before.origins.origins id ∨
      ∃ block opcode, after.fn.blocks.val[row.val]? = some block ∧ opcode ∈ block.instrs.val ∧
        EmittedOrigin lits.deref id (originAt after.origins.origins id) opcode := by
  cases changed with
  | @change original restored processed term read scan restoredAt rewritten =>
    rcases scan.emitted_origin id live with same | ⟨opcode, member, produced⟩
    · exact .inl same
    · refine .inr ⟨{ restored with instrs := processed.output, term := term }, opcode, ?_, member, produced⟩
      exact vector_get_set (List.getElem?_eq_some_iff.mp restoredAt).1

/-- Every non-unknown origin at a production RPO cursor points at
an already emitted instruction in one of the rows just traversed. -/
theorem PeepholeBlocks.emitted_origin {lits fi cfg start initial cursor final}
    (sweep : PeepholeBlocks lits fi cfg start initial cursor final) (unique : cfg.rpo.val.Nodup)
    (id : ssa.ValId) (live : originAt final.origins.origins id ≠ .Unknown) :
    originAt final.origins.origins id = originAt initial.origins.origins id ∨
      ∃ (index : Nat) (row : U32) (block : ssa.SsaBlock) (opcode : ssa.SsaInstr),
        start.val ≤ index ∧ index < cursor ∧ cfg.rpo.val[index]? = some row ∧
        final.fn.blocks.val[row.val]? = some block ∧ opcode ∈ block.instrs.val ∧
        EmittedOrigin lits.deref id (originAt final.origins.origins id) opcode := by
  induction sweep with
  | start => exact .inl rfl
  | @next i row before after earlier atRow step ih =>
    rcases step.emitted_origin id live with same | ⟨block, opcode, emittedAt, member, produced⟩
    · rw [same]
      rcases ih (same ▸ live) with initialValue | ⟨index, prior, block, opcode, lo, hi, atPrior, stored, member, produced⟩
      · exact .inl initialValue
      · refine .inr ⟨index, prior, block, opcode, lo, hi.trans (Nat.lt_succ_self _), atPrior, ?_, member, produced⟩
        have different : (UScalar.cast .Usize row).val ≠ prior.val := by
          rw [cast_usize]
          intro equal
          have sameRow : row = prior := UScalar.eq_of_val_eq equal
          have sameIndex := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atPrior).1
            (atPrior.trans (sameRow ▸ atRow).symm)
          omega
        obtain ⟨_, _, _, _, _, blocks, _, _⟩ := step.frame
        rwa [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]
    · exact .inr ⟨i.val, row, block, opcode, earlier.start_le, Nat.lt_succ_self _, atRow,
        by simpa only [cast_usize] using emittedAt, member, produced⟩

/-- A non-unknown read at any actual outer-loop cursor has a witness
in the code already emitted by the same invocation. -/
theorem PeepholeExecution.processed_origin {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    {cursor : Nat} {state : PeepholeBlockState} {id : ssa.ValId} {origin : opt.fold.Origin}
    (prefixScan : PeepholeBlocks input.literals fi run.cfg 0#usize
      ⟨initial, run.original, run.initialState⟩ cursor state)
    (observed : originAt state.origins.origins id = origin)
    (live : origin ≠ .Unknown) :
    ∃ (index : Nat) (row : U32) (block : ssa.SsaBlock) (opcode : ssa.SsaInstr),
      index < cursor ∧ run.cfg.rpo.val[index]? = some row ∧
      state.fn.blocks.val[row.val]? = some block ∧ opcode ∈ block.instrs.val ∧
      EmittedOrigin input.literals.deref id origin opcode := by
  have distinct := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  subst origin
  rcases prefixScan.emitted_origin distinct id live with seed | ⟨index, row, block, opcode, _, earlier, atRow,
    emittedAt, member, produced⟩
  · exact (live (seed.trans (run.initial_origin_unknown id.val))).elim
  · exact ⟨index, row, block, opcode, earlier, atRow, emittedAt, member, produced⟩

/-- The code that established an origin read in a row's instruction scan
occurs either in an earlier RPO row or before the current emitted chunk. -/
theorem PeepholeRowEntry.origin_before_column {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {start current : PeepholeRowState}
    {original : alloc.vec.Vec ssa.SsaInstr} {column : Nat} {emitted : ssa.SsaBlock}
    {id : ssa.ValId} {origin : opt.fold.Origin}
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi original 0#usize start column current)
    (rowAt : run.scanned.blocks.val[row.val]? = some emitted)
    (prefixCode : current.output.val <+: emitted.instrs.val)
    (read : opt.fold.origin current.origins.origins.deref id = ok origin)
    (live : origin ≠ .Unknown) :
    ∃ (originRow : U32) (target : ssa.SsaBlock) (position : Nat) (opcode : ssa.SsaInstr),
      run.scanned.blocks.val[originRow.val]? = some target ∧ target.instrs.val[position]? = some opcode ∧
      EmittedOrigin input.literals.deref id origin opcode ∧
      ((originRow = row ∧ position < current.output.val.length) ∨
        ∃ (earlier later : Nat), earlier < later ∧ run.cfg.rpo.val[earlier]? = some originRow ∧
          run.cfg.rpo.val[later]? = some row) := by
  have observed : origin = originAt current.origins.origins id := by
    simpa only [originAt, BeamcProofs.Ssa.deref_val] using peephole_origin_lookup read
  rcases visited.emitted_origin id (observed ▸ live) with same | ⟨opcode, member, placed⟩
  · obtain ⟨index, next, before, after, table, originalBlock, currentAt, nextAt, _, stateAt, earlier, changed, later⟩ := entry
    have originsAt : start.origins = before.origins := congrArg PeepholeRowState.origins stateAt
    have priorRead : originAt before.origins.origins id = origin := by
      rw [← originsAt, ← same, ← observed]
    obtain ⟨i, prior, block, opcode, past, atPrior, stored, member, placed⟩ :=
      run.processed_origin earlier priorRead live
    have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
    have distinct : (UScalar.cast .Usize row).val ≠ prior.val := by
      rw [cast_usize]
      intro sameRow
      have equal : row = prior := UScalar.eq_of_val_eq sameRow
      have sameIndex := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atPrior).1
        (atPrior.trans (equal ▸ currentAt).symm)
      omega
    have afterCurrent : after.fn.blocks.val[prior.val]? = some block := by
      obtain ⟨_, _, _, _, _, blocks, _, _⟩ := changed.frame
      rwa [blocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne distinct]
    have kept := later.unvisited_row (row := prior) (by
      intro j lower _ atJ
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atPrior).1 (atPrior.trans atJ.symm)
      omega)
    obtain ⟨position, found⟩ := List.mem_iff_getElem?.mp member
    exact ⟨prior, block, position, opcode, kept.trans afterCurrent, found, placed, .inr
      ⟨i, index.val, past, atPrior, currentAt⟩⟩
  · obtain ⟨position, found⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨suffix, contents⟩ := prefixCode
    have atCode : emitted.instrs.val[position]? = some opcode := by
      rwa [← contents, List.getElem?_append_left inside]
    exact ⟨row, emitted, position, opcode, rowAt, atCode, observed.symm ▸ placed, .inl ⟨rfl, inside⟩⟩

/-- A production origin identifies the instruction before and after the
final operand substitution, and its position in the reference output. -/
def LinkedPeephole.OriginInstruction {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Spec.FullSsa.Program} {external : Spec.FullMachine.Exports}
    (linked : LinkedPeephole run coordinates source target external) (row : U32)
    (prefixLength : Nat) (id : ssa.ValId) (origin : opt.fold.Origin) : Prop :=
    ∃ (originRow : U32) (block : ssa.SsaBlock) (position : Nat) (opcode rewritten : ssa.SsaInstr)
      (compiled : Spec.FullSsa.Block),
      EmittedOrigin input.literals.deref id origin opcode ∧
      opt.ir.instr_subst_uses opcode run.resolved = ok rewritten ∧
      run.updated.blocks.val[originRow.val]? = some block ∧ block.instrs.val[position]? = some rewritten ∧
      (target.blocks run.updated.mod_atom.val)[Extracted.CoreToFullSsa.blockPc run.updated
        run.replacement.referenceBase originRow.val + position]? = some compiled ∧
      Extracted.CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.original.entry.params.val
        rewritten (Extracted.CoreToFullSsa.programLink (funIndex := none) output) = some compiled ∧
      (∃ scanned, run.scanned.blocks.val[originRow.val]? = some scanned ∧ scanned.instrs.val[position]? = some opcode) ∧
      ((originRow = row ∧ position < prefixLength) ∨
        ∃ (earlier later : Nat), earlier < later ∧ run.cfg.rpo.val[earlier]? = some originRow ∧
          run.cfg.rpo.val[later]? = some row)

/-- Locate the final lowered instruction corresponding to an actual
origin read, after the final operand substitution has run. -/
theorem LinkedPeephole.origin_instruction_of_prefix {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Spec.FullSsa.Program} {external : Spec.FullMachine.Exports}
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {original : ssa.SsaBlock} {start current : PeepholeRowState} {column : Nat}
    {id : ssa.ValId} {origin : opt.fold.Origin}
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi original.instrs 0#usize start column current)
    {staged : ssa.SsaBlock} (stagedAt : run.scanned.blocks.val[row.val]? = some staged)
    (emittedPrefix : current.output.val <+: staged.instrs.val)
    (read : opt.fold.origin current.origins.origins.deref id = ok origin)
    (live : origin ≠ .Unknown) : linked.OriginInstruction row current.output.val.length id origin := by
  obtain ⟨originRow, origins, position, opcode, stored, atCode, established, ordered⟩ :=
    entry.origin_before_column visited stagedAt emittedPrefix read live
  obtain ⟨finalRow, finalAt, rewrites⟩ := run.final_code stored
  obtain ⟨rewritten, rewrittenAt, substitution⟩ := rewrites.code.2 position opcode atCode
  obtain ⟨compiled, address, lowers⟩ := linked.updated.instruction_at finalAt rewrittenAt
  rw [linked.entryParams, linked.updatedLink] at lowers
  exact ⟨originRow, finalRow, position, opcode, rewritten, compiled, established, substitution,
    finalAt, rewrittenAt, address, lowers, ⟨origins, stored, atCode⟩, ordered⟩

/-- Locate the final lowered instruction corresponding to an actual
origin read, after the final operand substitution has run. -/
theorem LinkedPeephole.origin_instruction {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Spec.FullSsa.Program} {external : Spec.FullMachine.Exports}
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {original : ssa.SsaBlock} {start current : PeepholeRowState} {column : Nat}
    {id : ssa.ValId} {origin : opt.fold.Origin}
    (atRow : run.original.blocks.val[row.val]? = some original)
    (entry : PeepholeRowEntry run row start)
    (visited : PeepholeRow input.literals.deref fi original.instrs 0#usize start column current)
    (prefixCode : current.output.val = ((coordinates.chunks row.val).take column).flatten)
    (read : opt.fold.origin current.origins.origins.deref id = ok origin)
    (live : origin ≠ .Unknown) : linked.OriginInstruction row current.output.val.length id origin := by
  obtain ⟨staged, _, stagedAt, _, contents, _⟩ := (coordinates.row atRow).code
  have emittedPrefix : current.output.val <+: staged.instrs.val := by
    refine ⟨((coordinates.chunks row.val).drop column).flatten, ?_⟩
    rw [prefixCode, ← List.flatten_append, List.take_append_drop, contents]
  exact linked.origin_instruction_of_prefix entry visited stagedAt emittedPrefix read live

theorem emitted_chunk_at {chunks : List (List ssa.SsaInstr)} {position : Nat} {opcode : ssa.SsaInstr}
    (emitted : chunks.flatten[position]? = some opcode) :
    ∃ column chunk offset, chunks[column]? = some chunk ∧ chunk[offset]? = some opcode ∧
      position = (chunks.take column).flatten.length + offset := by
  induction chunks generalizing position with
  | nil =>
    cases position <;> cases emitted
  | cons first rest ih =>
    rw [List.flatten_cons] at emitted
    by_cases initial : position < first.length
    · rw [List.getElem?_append_left initial] at emitted
      exact ⟨0, first, position, rfl, emitted, by simp⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt initial)] at emitted
      obtain ⟨column, chunk, offset, read, wrote, index⟩ := ih emitted
      refine ⟨column + 1, chunk, offset, read, wrote, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega

/-- Read the origin's exact source instruction call from the staged
opcode's position and the production scan's chunk boundaries. -/
theorem LinkedPeephole.OriginInstruction.source_site {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Spec.FullSsa.Program} {external : Spec.FullMachine.Exports}
    {linked : LinkedPeephole run coordinates source target external}
    {row : U32} {prefixLength : Nat} {id : ssa.ValId} {origin : opt.fold.Origin}
    (recorded : linked.OriginInstruction row prefixLength id origin)
    (reached : row ∈ run.cfg.rpo.val) :
    ∃ (originRow : U32) (block : ssa.SsaBlock) (destinationColumn offset : Nat)
      (chunk : List ssa.SsaInstr) (opcode : ssa.SsaInstr) (start : PeepholeRowState),
      run.original.blocks.val[originRow.val]? = some block ∧
      (coordinates.chunks originRow.val)[destinationColumn]? = some chunk ∧
      chunk[offset]? = some opcode ∧ EmittedOrigin input.literals.deref id origin opcode ∧
      PeepholeRowEntry run originRow start ∧
      PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start destinationColumn
        (((coordinates.chunks originRow.val).take destinationColumn).flatten) chunk ∧
      ((originRow = row ∧ coordinates.column originRow.val destinationColumn + offset < prefixLength) ∨
        ∃ (earlier later : Nat), earlier < later ∧ run.cfg.rpo.val[earlier]? = some originRow ∧
          run.cfg.rpo.val[later]? = some row) := by
  obtain ⟨originRow, targetBlock, position, opcode, rewritten, compiled, description, _, atTarget, _, _, _,
    ⟨staged, atStage, stored⟩, ordered⟩ := recorded
  have inside := (List.getElem?_eq_some_iff.mp atTarget).1
  rw [run.function_frame.2.2.1] at inside
  let original := run.original.blocks.val[originRow.val]
  have originalAt : run.original.blocks.val[originRow.val]? = some original := List.getElem?_eq_getElem inside
  have geometry := coordinates.row originalAt
  obtain ⟨actual, _, actualAt, _, flattened, _⟩ := geometry.code
  cases Option.some.inj (actualAt.symm.trans atStage)
  rw [flattened] at stored
  obtain ⟨column, chunk, offset, chunkAt, opcodeAt, positionAt⟩ := emitted_chunk_at stored
  have originReached : originRow ∈ run.cfg.rpo.val := by
    rcases ordered with ⟨rfl, _⟩ | ⟨earlier, _, _, present, _⟩
    · exact reached
    · exact List.mem_of_getElem? present
  obtain ⟨start, entry, sites⟩ := geometry.visited originRow rfl originReached
  exact ⟨originRow, original, column, offset, chunk, opcode, start, originalAt, chunkAt, opcodeAt,
    description, entry, sites chunkAt, positionAt ▸ ordered⟩

end BeamcProofs.Opt.FullPassSound.Fold
