import BeamcProofs.Sim.MachToIsa.A64FrameEv
import BeamcProofs.Sim.MachToIsa.A64RunIn

/-!
# AArch64 frame words run within their bytes

The production `FrameEnter` / `FrameExit` words (`a64_emit_frameEnter` / `a64_emit_frameExit`)
fall through word by word (`A64Falls`: `sub`/`add sp, sp, #imm` and `str`/`stp`/`ldr`/`ldp` on
`SP`), so their `Star` runs are forced `RunWithin` runs inside the words
(`a64_runWithin_of_star`), ending in a state related to the `MachEv` frame posts.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach MachEv

/-- **The production `FrameEnter` words run within their bytes** to a state related to a
`MachEv.FrameEnterPost` state. -/
theorem a64_emit_frameEnter_machEvIn (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameEnter frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧
      ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
          s'.pc = s.pc + 4 * ws.length ∧
          FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs st.saved_csr_mask.val) frame.val m m' ∧
          RegsRel m' s' := by
  obtain ⟨e', ws, he, hb, hl, falls, hr⟩ := a64_emit_frameEnter e st ops i pb frame hop hf hbuf
  refine ⟨e', ws, he, hb, hl, fun code s m hc hrel => ?_⟩
  obtain ⟨m', post, rel⟩ := a64_frameEnter_postAt (4 * ws.length) hf s m hrel
  exact ⟨_, m', a64_runWithin_of_star falls (F := a64EnterState frame.val st.saved_csr_mask.val (4 * ws.length)) hr (fun _ => rfl) code s hc,
    rfl, post, rel⟩

/-- **The production `FrameExit` words run within their bytes** to a state related to a
`MachEv.FrameExitPost` state. -/
theorem a64_emit_frameExit_machEvIn (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameExit frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧
      ∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
        ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
          s'.pc = s.pc + 4 * ws.length ∧
          FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs st.saved_csr_mask.val) frame.val m m' ∧
          RegsRel m' s' := by
  obtain ⟨e', ws, he, hb, hl, falls, hr⟩ := a64_emit_frameExit e st ops i pb frame hop hf hbuf
  refine ⟨e', ws, he, hb, hl, fun code s m hc hrel => ?_⟩
  obtain ⟨m', post, rel⟩ := a64_frameExit_postAt (4 * ws.length) hf s m hrel
  exact ⟨_, m', a64_runWithin_of_star falls (F := a64ExitState frame.val st.saved_csr_mask.val (4 * ws.length)) hr (fun _ => rfl) code s hc,
    rfl, post, rel⟩

end BeamcProofs.Sim
