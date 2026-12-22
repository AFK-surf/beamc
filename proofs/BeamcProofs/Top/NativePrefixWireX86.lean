import BeamcProofs.Top.NativePrefixX86
import BeamcProofs.Top.ThunkReturn

/-!
# The statement's object-text premises on the image's text (owner K2)

The statement gives THUNK-RETURN and the return landing on the loaded object's text `code ++ pad`
and relocations `relocs ++ extra` (`DriverAgrees`); the engine runs on the image's `code` /
`relocs` (Front B's pad transfer, `PrefixX86.nativeMachEvConcl_prefix`). Both premises speak only
of states outside the text (a thunk entry `externPc off`, past every text below `2^64`; the landing
`ret ≥ length`), where the two machines have the same edges (`PrefixX86.eventEdge_prefix_iff`).
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The return landing on a text is the landing on any shorter text. -/
theorem returnLandingX86_shorter {code code' : List Std.U8} {abi : EventABI X86St W} {mabi : Abi}
    {prog : Prog} {ret : Nat} (h : ReturnLandingX86 code' abi mabi prog ret)
    (hlen : code.length ≤ code'.length) : ReturnLandingX86 code abi mabi prog ret :=
  { h with outside := Nat.le_trans hlen h.outside }

/-- **THUNK-RETURN on the object's text is THUNK-RETURN on the image's text**: a thunk entry
`externPc off` is past the whole object text (below `2^64`), where the two machines agree. -/
theorem ThunkReturnX86.of_prefix {code pad : List Std.U8} {relocs extra : List Reloc}
    (hextra : ∀ r ∈ extra, code.length ≤ r.offset.val) (hlen : (code ++ pad).length ≤ 2 ^ 64)
    {abi : EventABI X86St W} {runtime : Runtime W} {costs : Nat → Option Nat} {mabi : Abi}
    {prog : Prog} {tbl : AbiTable W} {sym : Callee → String} {scratch : Callee → List Nat}
    {rows : Nat → Option (Nat × List FLoc)}
    (h : ThunkReturnX86 (code ++ pad) (relocs ++ extra) dataAddr abi runtime (x86RedsBackend (code ++ pad))
      costs mabi prog tbl sym scratch rows) :
    ThunkReturnX86 code relocs dataAddr abi runtime (x86RedsBackend code) costs mabi prog tbl sym scratch
      rows := by
  intro c off hrel t ms1 hpc running hc csok pre sep ctx lim lo hi guard inm pend env al chain enter
  obtain ⟨r, hr, hr'⟩ := hrel
  obtain ⟨steps, noRet, ends, live, grow⟩ :=
    h c off ⟨r, List.mem_append_left _ hr, hr'⟩ t ms1 hpc running hc csok pre sep ctx lim lo hi guard inm
      pend env al chain enter
  have past : (code ++ pad).length ≤ t.pc := by rw [hpc]; unfold externPc; omega
  have site : PrefixX86.SiteNext code costs t.pc := fun _ _ bs i hb hd => by
    have := hb.end_le; have := PrefixX86.decode_nonempty hd; simp at past; omega
  have same : ∀ {o v}, X86Edge (code ++ pad) (relocs ++ extra) dataAddr abi runtime
      (x86RedsBackend (code ++ pad)) costs ⟨t, ms1.proc.world⟩ o v ↔
      X86Edge code relocs dataAddr abi runtime (x86RedsBackend code) costs ⟨t, ms1.proc.world⟩ o v :=
    PrefixX86.eventEdge_prefix_iff hextra (Or.inr past) site
  refine ⟨fun out v e => steps out v (same.mpr e), noRet, ends, ?_, grow⟩
  rcases live with ⟨out, v, e⟩ | fin | stop
  · exact Or.inl ⟨out, v, same.mp e⟩
  · exact Or.inr (Or.inl fin)
  · exact Or.inr (Or.inr stop)

end BeamcProofs.Top
