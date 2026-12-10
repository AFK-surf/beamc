import BeamcProofs.Top

/-!
# F0-RUN-TRACE: one compilation run as a single named premise

The top theorems are about every `obj` the certified build produces. The build's stages cannot be
evaluated in the kernel: the extracted loops are Aeneas `loop` fixpoints over irreducible globals.
This is gate G0 of `F0.md`, "Closing F0 on one program". So the instance on one real program does
not compute the run. It takes the run as **one** premise, `RunTrace`, about concrete stage values:
the decoded modules, the lifted, optimized, lowered and selected programs, the image and the
loaded output.

The witness of every row of the closure table speaks about these concrete values (`st.core`,
`st.optimized`, `st.low`, `st.mach`, `img`, `obj`) and refers to the fields of this structure, and
nothing else about the run.

`F0-RUN-TRACE` is a named premise, at ASSUMED level. It states the actual result of the Rust
pipeline on that input, and is checked outside the kernel. Its evidence is a CI step that evaluates
the extracted Lean functions stage by stage on the input and compares the result with the exported
data; the Rust export script is in the repository. No `native_decide`.

A non-zero headline obtained through `RunTrace.sound` holds **under `F0-RUN-TRACE`**. G0a (running
the build in the kernel, or a stepwise equation proof) stays open.
-/

namespace BeamcProofs.Top.F0

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top

/-- **`F0-RUN-TRACE`**: the certified build turns `raw` into the concrete stages `st`, the
encoder's image `img` and the loaded driver output `obj`.

* `ran`: the driver output, the top theorem's subject.
* `compiled`: the same shape `EndToEndObligations.compilation` consumes, from
  `Orch.compileProgram_spec`. It holds every extracted stage (`CompileSpec`: decode, lift, the
  certified optimizer step, `lower_rt`, selection), the reflection imports, and the encoder's
  `finish`.
* `agrees`: the loaded sections are the encoder's image (`DriverAgrees`).

Every value is concrete: `st`, `img` and `obj` are the exported data of the run. -/
structure RunTrace (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : witness.ProgramWitness) (st : Stages) (img obj : Image) : Prop where
  ran : prod.driver raw target witness = some obj
  compiled : ∃ (eR : prod.Ends) (extra : alloc.vec.Vec ssa.FuncId) (e1 : prod.Ends),
    CompileSpec certifiedMode (prod.canonicalOrder raw) target witness
      (alloc.vec.Vec.deref extra) st ∧
    prod.ends.extra_external eR st.low = ok extra ∧
    prod.ends.finish eR st.mach target = ok (.Ok img, e1)
  agrees : DriverAgrees obj img

/-- The driver is a function: any output of it on the traced input is the traced `obj`. -/
theorem RunTrace.obj_eq {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {st : Stages} {img obj obj' : Image}
    (trace : RunTrace prod raw target witness st img obj)
    (ran' : prod.driver raw target witness = some obj') : obj' = obj := by
  rw [trace.ran] at ran'
  exact (Option.some.inj ran').symm

/-- **The instance on one run.** Under `F0-RUN-TRACE`, with the premises and the open obligations
stated for the concrete stages of that run (not for every program), the loaded output refines its
source program. Every row of the closure table supplies one argument here. -/
theorem RunTrace.sound {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World)
    (block : List Std.U8 → Nat → beamc_core.mach.MachOp → Prop) {prod : Production}
    {raw : List (Slice Std.U8)} {target : Target} {witness : witness.ProgramWitness}
    {st : Stages} {img obj : Image}
    (trace : RunTrace prod raw target witness st img obj)
    (coherent : model.Coherent)
    (inFragment : ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment model.link m (moduleLiterals model.link st.beam.modules.val i))
    (interned : model.InternedAtomsAgree)
    (linkTable : model.link.names = st.core.atom_table.val)
    (obligations : OpenObligations isa reds model block certifiedMode st witness img obj) :
    ∃ source, SourceProgramOf model.link st.beam source ∧
      EndToEndRefines isa reds model obj source := by
  obtain ⟨_, _, _, spec, _, _⟩ := trace.compiled
  exact compilation_sound isa reds model block spec trace.agrees coherent inFragment interned
    linkTable obligations

end BeamcProofs.Top.F0
