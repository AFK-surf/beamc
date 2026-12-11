/-
Clause 1 of `LoaderShape` (DECODE row, E1): every module `decode_module` returns has the
`LoaderShape` operand shapes, given that its atoms resolve through `link` and its literals
convert. The facts come from the production validator (`crates/beamc-core/src/beam/validate.rs`):
`check_instr_operands` (operand count, kinds and ranges, `check_loader_shape`) and
`check_labels` (every label operand names a `label` instruction).
-/
import BeamcProofs.Top.LoaderShape
import BeamcProofs.Frontend.DecodeShapeChecks

namespace BeamcProofs.Top.Loader

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Spec FullMachine
open BeamcProofs.Frontend

/-! ### Operand resolution -/

private theorem context_eq {link : Frontend.Linkage} {m : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m literals = some ctx) :
    ctx.link = link ∧ ctx.module = m ∧ ctx.literals = literals ∧
      ctx.offsets = Frontend.instructionOffsets m := by
  unfold Frontend.moduleContext at h
  cases ha : Frontend.atomId link m 0 with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    have e := Option.some.inj h
    subst e
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem labelOk_of {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (hctx : Frontend.moduleContext link m literals = some ctx) (hcode : m.code = d.code)
    {dv : alloc.vec.Vec Bool} (hl : beam.validate.check_labels d = ok (.Ok dv))
    (arity : ∀ ins ∈ d.code.val, ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) =
      ok (some oi) ∧ ins.args.val.length = oi.arity.val)
    {l : U32} (nz : l.val ≠ 0) (rng : ArgInRange d (alloc.vec.Vec.deref dv) (.Label l)) :
    LabelOk ctx (.Label l) := by
  obtain ⟨_, hm, _, hoff⟩ := context_eq hctx
  have marked : dv.val[l.val]? = some true := by
    rcases rng with z | ⟨hlt, hv⟩
    · exact absurd z nz
    · have hlt' : l.val < dv.val.length := by simpa using hlt
      rw [List.getElem?_eq_getElem hlt']
      simpa using hv
  obtain ⟨index, ht, hlen⟩ := labelDefined_target arity (check_labels_defined hl _ marked)
  have ht' : Frontend.target m l.val = some index := by
    simp only [Frontend.target, Frontend.labels, hcode] at ht ⊢
    exact ht
  unfold LabelOk Frontend.Context.jumpTarget Frontend.Context.pc
  simp only [nz, ↓reduceIte, hm, ht', hoff, Option.bind_some, Frontend.instructionOffsets]
  rw [Option.isSome_iff_exists]
  refine ⟨_, Array.getElem?_eq_getElem (by simp [List.length_scanl, hcode]; omega)⟩

theorem srcOk_of {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome)
    {defined : Slice Bool} {a : BeamArg} (src : IsSource a) (rng : ArgInRange d defined a) :
    SrcOk ctx a := by
  obtain ⟨hlink, hm, hlit, _⟩ := context_eq hctx
  unfold SrcOk Frontend.Context.src
  rw [hlink, hm, hlit]
  cases a
  all_goals first
    | (exfalso; exact src)
    | skip
  all_goals simp only [Frontend.source, Frontend.register, Frontend.immediate]
  -- registers
  all_goals try (simp [show _ < 1024 from rng])
  · -- `LiteralInt`
    simp
  · -- `BigInt`
    rename_i b
    have := signedBytes_isSome (bytes := b.val) rng
    simp [Option.isSome_iff_exists] at this ⊢
    obtain ⟨v, hv⟩ := this
    first
      | exact ⟨v, hv⟩
      | exact ⟨_, Or.inr ⟨v, hv, rfl⟩⟩
      | simp [hv]
  · -- `Atom`
    rename_i i
    have hi : i.val < d.atoms.val.length := rng
    have mem : d.atoms.val[i.val] ∈ link.names := atomsIn _ (List.getElem_mem hi)
    have some : (link.names.idxOf? d.atoms.val[i.val]).isSome := List.isSome_idxOf?.mpr mem
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp some
    simp [Frontend.atomId, hatoms, List.getElem?_eq_getElem hi, hid]
  · -- `LiteralRef`
    rename_i i
    have hi : i.val < literals.length := by
      have : i.val < d.literals.val.length := rng
      omega
    have hs := litSome _ (List.getElem_mem hi)
    simp [List.getElem?_eq_getElem hi, hs]
  · simp
  · simp
  · simp

theorem regOk_of {d : BeamModule} {defined : Slice Bool} {a : BeamArg} (reg : IsReg a)
    (rng : ArgInRange d defined a) : RegOk a := by
  unfold RegOk
  cases a
  all_goals first
    | (exfalso; exact reg)
    | simp [Frontend.register, show _ < 1024 from rng]

theorem atomOk_of {link : Frontend.Linkage} {m d : BeamModule}
    {literals : List (Option FullVal)} {ctx : Frontend.Context}
    (hctx : Frontend.moduleContext link m literals = some ctx)
    (hatoms : m.atoms = d.atoms) (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    {defined : Slice Bool} {i : U32} (rng : ArgInRange d defined (.Atom i)) :
    AtomOk ctx (.Atom i) := by
  obtain ⟨hlink, hm, _, _⟩ := context_eq hctx
  have hi : i.val < d.atoms.val.length := rng
  have mem : d.atoms.val[i.val] ∈ link.names := atomsIn _ (List.getElem_mem hi)
  have some : (link.names.idxOf? d.atoms.val[i.val]).isSome := List.isSome_idxOf?.mpr mem
  obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp some
  unfold AtomOk Frontend.Context.atom
  rw [hlink, hm]
  simp [Frontend.atomId, hatoms, List.getElem?_eq_getElem hi, hid]

/-! ### Operand lists of each spec -/

private theorem len2 {α} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

private theorem len3 {α} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

private theorem len4 {α} {l : List α} (h : l.length = 4) : ∃ a b c e, l = [a, b, c, e] := by
  match l, h with
  | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩

private theorem len1 {α} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

/-- The kind facts at one position, for a spec whose bytes are known. -/
private theorem kindAt {d : BeamModule} {op : U16} {spec : Str} {args : List BeamArg}
    {bytes : List U8} (hs : spec.val = bytes)
    (kinds : ∀ j (hj : j < spec.val.length), ∃ ha : j < args.length,
      beam.validate.operand_kind_ok d op spec.val[j] args[j] = ok true)
    (j : Nat) (hj : j < bytes.length) (b : U8) (hb : bytes[j]? = some b) (a : BeamArg)
    (ha : args[j]? = some a) : beam.validate.operand_kind_ok d op b a = ok true := by
  obtain ⟨hl, k⟩ := kinds j (by rw [hs]; exact hj)
  have e1 : spec.val[j]'(by rw [hs]; exact hj) = b := by
    have : spec.val[j]? = some b := by rw [hs]; exact hb
    rw [List.getElem?_eq_getElem (by rw [hs]; exact hj)] at this
    exact Option.some.inj this
  have e2 : args[j]'hl = a := by
    rw [List.getElem?_eq_getElem hl] at ha
    exact Option.some.inj ha
  rw [e1, e2] at k
  exact k

/-- The kinds at every position of an instruction whose spec bytes are known. -/
private abbrev Kinds (d : BeamModule) (ins : BeamInstr) (spec : Str) : Prop :=
  ∀ j (hj : j < spec.val.length), ∃ ha : j < ins.args.val.length,
    beam.validate.operand_kind_ok d ins.opcode spec.val[j] ins.args.val[j] = ok true

private theorem shape_LS {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 2)
    (k : Kinds d ins (toStr "LS")) : ∃ l s, ins.args.val = [.Label l, s] ∧ IsSource s := by
  obtain ⟨a0, a1, h⟩ := len2 len
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LS k 0 (by simp) _ rfl a0 (by simp [h]))
  exact ⟨l, a1, h, kind_source (kindAt spec_LS k 1 (by simp) _ rfl a1 (by simp [h]))⟩

private theorem shape_LSS {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 3)
    (k : Kinds d ins (toStr "LSS")) :
    ∃ l s t, ins.args.val = [.Label l, s, t] ∧ IsSource s ∧ IsSource t := by
  obtain ⟨a0, a1, a2, h⟩ := len3 len
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSS k 0 (by simp) _ rfl a0 (by simp [h]))
  exact ⟨l, a1, a2, h, kind_source (kindAt spec_LSS k 1 (by simp) _ rfl a1 (by simp [h])),
    kind_source (kindAt spec_LSS k 2 (by simp) _ rfl a2 (by simp [h]))⟩

private theorem shape_LSUA {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 4)
    (k : Kinds d ins (toStr "LSUA")) :
    ∃ l s v i, ins.args.val = [.Label l, s, .Unsigned v, .Atom i] ∧ IsSource s := by
  obtain ⟨a0, a1, a2, a3, h⟩ := len4 len
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSUA k 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨v, rfl⟩ := kind_unsigned (kindAt spec_LSUA k 2 (by simp) _ rfl a2 (by simp [h]))
  obtain ⟨i, rfl⟩ := kind_atom (kindAt spec_LSUA k 3 (by simp) _ rfl a3 (by simp [h]))
  exact ⟨l, a1, v, i, h, kind_source (kindAt spec_LSUA k 1 (by simp) _ rfl a1 (by simp [h]))⟩

private theorem shape_LSAA {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 4)
    (k : Kinds d ins (toStr "LSAA")) :
    ∃ l s i j, ins.args.val = [.Label l, s, .Atom i, .Atom j] ∧ IsSource s := by
  obtain ⟨a0, a1, a2, a3, h⟩ := len4 len
  obtain ⟨l, rfl⟩ := kind_label (kindAt spec_LSAA k 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨i, rfl⟩ := kind_atom (kindAt spec_LSAA k 2 (by simp) _ rfl a2 (by simp [h]))
  obtain ⟨j, rfl⟩ := kind_atom (kindAt spec_LSAA k 3 (by simp) _ rfl a3 (by simp [h]))
  exact ⟨l, a1, i, j, h, kind_source (kindAt spec_LSAA k 1 (by simp) _ rfl a1 (by simp [h]))⟩

private theorem shape_UMU {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 3)
    (k : Kinds d ins (toStr "UMU")) :
    ∃ u heap w, ins.args.val = [.Unsigned u, heap, .Unsigned w] := by
  obtain ⟨a0, a1, a2, h⟩ := len3 len
  obtain ⟨u, rfl⟩ := kind_unsigned (kindAt spec_UMU k 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨w, rfl⟩ := kind_unsigned (kindAt spec_UMU k 2 (by simp) _ rfl a2 (by simp [h]))
  exact ⟨u, a1, w, h⟩

private theorem shape_MU {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 2)
    (k : Kinds d ins (toStr "MU")) : ∃ heap w, ins.args.val = [heap, .Unsigned w] := by
  obtain ⟨a0, a1, h⟩ := len2 len
  obtain ⟨w, rfl⟩ := kind_unsigned (kindAt spec_MU k 1 (by simp) _ rfl a1 (by simp [h]))
  exact ⟨a0, w, h⟩

private theorem shape_UU {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 2)
    (k : Kinds d ins (toStr "UU")) : ∃ n r, ins.args.val = [.Unsigned n, .Unsigned r] := by
  obtain ⟨a0, a1, h⟩ := len2 len
  obtain ⟨n, rfl⟩ := kind_unsigned (kindAt spec_UU k 0 (by simp) _ rfl a0 (by simp [h]))
  obtain ⟨r, rfl⟩ := kind_unsigned (kindAt spec_UU k 1 (by simp) _ rfl a1 (by simp [h]))
  exact ⟨n, r, h⟩

private theorem shape_l {d : BeamModule} {ins : BeamInstr} (len : ins.args.val.length = 1)
    (k : Kinds d ins (toStr "l")) : ∃ regs, ins.args.val = [.List regs] := by
  obtain ⟨a0, h⟩ := len1 len
  obtain ⟨regs, rfl⟩ := kind_list (kindAt spec_l k 0 (by simp) _ rfl a0 (by simp [h]))
  exact ⟨regs, h⟩

private theorem cast_op {op : U16} {X : U32} (h : op.val = X.val) : UScalar.cast .U32 op = X :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; exact h)

/-- The table entry of an instruction whose opcode is known. -/
private theorem entry_of {ins : BeamInstr} {oi oi0 : beam.opcodes.OpInfo} {X : U32}
    (hoi : beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) = ok (some oi))
    (hX : ins.opcode.val = X.val) (h0 : beam.opcodes.op_info X = ok (some oi0)) : oi = oi0 := by
  rw [cast_op hX, h0] at hoi
  exact (Option.some.inj (Result.ok_injective hoi)).symm

private theorem is_type_test_of {op : U16} (h : op.val ∈ Fragment.typeTestOps) :
    beam.validate.is_type_test op = ok true := by
  simp only [Fragment.typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold beam.validate.is_type_test
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show op = 45#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 46#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 47#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 49#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 50#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 51#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 53#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 55#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 77#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 114#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 115#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 129#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 159#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 186#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 187#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl
  · rw [show op = 190#u16 from UScalar.eq_of_val_eq (by simpa using h)]; rfl

/-! ### Clause 1 -/

set_option maxHeartbeats 1000000 in
/-- **Clause 1 of `LoaderShape`**: a module `decode_module` returns (`d`; `m` shares its code,
atoms and literals, as `Top.stripReflection` does) has every instruction of the five groups in a
`LoaderShape` shape, when its atoms are names of `link` and its literals convert. -/
theorem loaderShape_of_decoded {bytes : Slice U8} {d m : BeamModule} {link : Frontend.Linkage}
    {literals : List (Option FullVal)} (h : beam.decode_module bytes = ok (.Ok d))
    (hcode : m.code = d.code) (hatoms : m.atoms = d.atoms) (hlits : m.literals = d.literals)
    (atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names)
    (litLen : literals.length = d.literals.val.length) (litSome : ∀ x ∈ literals, x.isSome) :
    LoaderShape link m literals := by
  obtain ⟨dv, hl, ops⟩ := decode_module_operands h
  have arity := fun ins mem => check_instr_operands_arity (ops ins mem)
  intro ctx hctx index ins hins
  have mem : ins ∈ d.code.val := by rw [← hcode]; exact List.mem_of_getElem? hins
  have hops := ops ins mem
  obtain ⟨⟨r, hr⟩, hshape⟩ := check_instr_operands_parts hops
  have rng : ∀ a ∈ ins.args.val, ArgInRange d (alloc.vec.Vec.deref dv) a := by
    intro a am; exact check_args_ranges_all hr a (by simpa using am)
  obtain ⟨oi, hoi, len, kinds⟩ := check_instr_operands_facts hops
  have kinds' : Kinds d ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  obtain ⟨p159, p186, p190, pheap, ptt, ptrim, pyregs, _⟩ := check_loader_shape_parts hshape
  have src := fun {a : BeamArg} (s : IsSource a) (am : a ∈ ins.args.val) =>
    srcOk_of hctx hatoms hlits atomsIn litLen litSome s (rng a am)
  have lab : ∀ l, ins.opcode.val ∈ Fragment.typeTestOps → ins.args.val[0]? = some (.Label l) →
      LabelOk ctx (.Label l) := by
    intro l op h0
    have nz := type_test_fail_label_ok_true ptt (is_type_test_of op) l h0
    exact labelOk_of hctx hcode hl arity nz (rng _ (List.mem_of_getElem? h0))
  refine ⟨fun op => ?_, fun op => ?_, fun op => ?_, fun op => ?_, fun op => ?_⟩
  · -- frame
    simp only [Fragment.frameOps, List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with op | op | op
    · cases entry_of hoi (X := 13#u32) (by rw [op]; rfl) opInfo_13
      obtain ⟨u, heap, w, hargs⟩ := shape_UMU (by simpa using len) kinds'
      simp only [frameShape, op, hargs]
      exact (heap_need_ok_true pheap).1 op heap (by simp [hargs])
    · cases entry_of hoi (X := 136#u32) (by rw [op]; rfl) opInfo_136
      obtain ⟨n, r, hargs⟩ := shape_UU (by simpa using len) kinds'
      simp only [frameShape, op, hargs]
      exact trim_ok_true ptrim op n r (by simp [hargs]) (by simp [hargs])
    · cases entry_of hoi (X := 172#u32) (by rw [op]; rfl) opInfo_172
      obtain ⟨regs, hargs⟩ := shape_l (by simpa using len) kinds'
      simp only [frameShape, op, hargs]
      exact init_yregs_ok_true pyregs op regs (by simp [hargs])
  · -- type tests
    have opm := op
    simp only [Fragment.typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with op | op | op | op | op | op | op | op | op | op | op | op | op | op | op | op
    · cases entry_of hoi (X := 45#u32) (by rw [op]; rfl) opInfo_45
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 46#u32) (by rw [op]; rfl) opInfo_46
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 47#u32) (by rw [op]; rfl) opInfo_47
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 49#u32) (by rw [op]; rfl) opInfo_49
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 50#u32) (by rw [op]; rfl) opInfo_50
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 51#u32) (by rw [op]; rfl) opInfo_51
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 53#u32) (by rw [op]; rfl) opInfo_53
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 55#u32) (by rw [op]; rfl) opInfo_55
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 77#u32) (by rw [op]; rfl) opInfo_77
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 114#u32) (by rw [op]; rfl) opInfo_114
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 115#u32) (by rw [op]; rfl) opInfo_115
      obtain ⟨l, s, t, hargs, hs, ht⟩ := shape_LSS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs]), src ht (by simp [hargs])⟩
    · cases entry_of hoi (X := 129#u32) (by rw [op]; rfl) opInfo_129
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs])⟩
    · cases entry_of hoi (X := 159#u32) (by rw [op]; rfl) opInfo_159
      obtain ⟨l, s, v, i, hargs, hs⟩ := shape_LSUA (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]), src hs (by simp [hargs]),
        tagged_tuple_arity_ok_true p159 op v (by simp [hargs]),
        atomOk_of hctx hatoms atomsIn (rng _ (by simp [hargs]))⟩
    · cases entry_of hoi (X := 186#u32) (by rw [op]; rfl) opInfo_186
      obtain ⟨l, s, hargs, hs⟩ := shape_LS (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]),
        regOk_of (native_record_source_ok_true p186 (.inl op) s (by simp [hargs]))
          (rng _ (by simp [hargs]))⟩
    · cases entry_of hoi (X := 187#u32) (by rw [op]; rfl) opInfo_187
      obtain ⟨l, s, i, j, hargs, hs⟩ := shape_LSAA (by simpa using len) kinds'
      simp only [typeTestShape, op, hargs]
      exact ⟨lab l opm (by simp [hargs]),
        regOk_of (native_record_source_ok_true p186 (.inr (.inl op)) s (by simp [hargs]))
          (rng _ (by simp [hargs])),
        atomOk_of hctx hatoms atomsIn (rng _ (by simp [hargs])),
        atomOk_of hctx hatoms atomsIn (rng _ (by simp [hargs]))⟩
    · cases entry_of hoi (X := 190#u32) (by rw [op]; rfl) opInfo_190
      obtain ⟨l, s, t, hargs, hs, ht⟩ := shape_LSS (by simpa using len) kinds'
      obtain ⟨i, rfl⟩ := record_scope_ok_true p190 op t (by simp [hargs])
      simp only [typeTestShape, op, hargs]
      have ir : i.val < d.atoms.val.length := rng (.Atom i) (by simp [hargs])
      exact ⟨lab l opm (by simp [hargs]),
        regOk_of (native_record_source_ok_true p186 (.inr (.inr op)) s (by simp [hargs]))
          (rng _ (by simp [hargs])),
        by obtain ⟨_, hm, _, _⟩ := context_eq hctx; rw [hm]; show i.val < m.atoms.val.length;
           rw [hatoms]; exact ir⟩
  · -- timeout
    simp only [Fragment.timeoutOps, List.mem_cons, List.not_mem_nil, or_false] at op
    cases entry_of hoi (X := 22#u32) (by rw [op]; rfl) opInfo_22
    exact ⟨op, List.length_eq_zero_iff.mp (by simpa using len)⟩
  · -- test_heap
    simp only [Fragment.testHeapOps, List.mem_cons, List.not_mem_nil, or_false] at op
    cases entry_of hoi (X := 16#u32) (by rw [op]; rfl) opInfo_16
    obtain ⟨heap, w, hargs⟩ := shape_MU (by simpa using len) kinds'
    simp only [testHeapShape, op, hargs]
    exact (heap_need_ok_true pheap).2 op heap (by simp [hargs])
  · -- on_load
    simp only [Fragment.onLoadOps, List.mem_cons, List.not_mem_nil, or_false] at op
    cases entry_of hoi (X := 149#u32) (by rw [op]; rfl) opInfo_149
    exact ⟨op, List.length_eq_zero_iff.mp (by simpa using len)⟩

end BeamcProofs.Top.Loader
