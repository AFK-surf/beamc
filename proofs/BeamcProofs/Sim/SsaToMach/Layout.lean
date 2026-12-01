/- Liveness and noninterference obligations for assigning location operands. -/
import BeamcProofs.Sim.SsaToMach.Machine

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc)

structure Layout where
  place : Placement
  live : Point → Ssa.ValId → Prop

def Layout.Protects (a : Layout) (pt : Point) (ds : List Ssa.ValId) : Prop :=
  ∀ x, a.live pt x → ∀ d ∈ ds, a.place pt.func x = a.place pt.func d → x = d

def Layout.BindSafe (a : Layout) (pt pt' : Point) (ds : List Ssa.ValId) : Prop :=
  (∀ x, a.live pt' x → x ∉ ds → a.live pt x) ∧ a.Protects pt' ds

def ResumeOK (p : Ssa.Program) (a : Layout) (pt : Point)
    (ds : List Ssa.ValId) (exc : Option Ssa.BlockId) : Prop :=
  a.Protects pt ds ∧ ∀ b blk, exc = some b → Ssa.blockOf p pt.func b = some blk →
    a.Protects ⟨pt.func, b, 0⟩ blk.params

/-- A suspended frame needs both its normal continuation's old values and the values that
remain live on the exception edge. Results and exception parameters are written on resumption. -/
def Saved (p : Ssa.Program) (a : Layout) (pt : Point)
    (ds : List Ssa.ValId) (exc : Option Ssa.BlockId) (x : Ssa.ValId) : Prop :=
  (a.live pt x ∧ x ∉ ds) ∨ ∃ b blk, exc = some b ∧ Ssa.blockOf p pt.func b = some blk ∧
    a.live ⟨pt.func, b, 0⟩ x ∧ x ∉ blk.params

def EffectOK (p : Ssa.Program) (a : Layout) (pt : Point) : Except Nat (Action Nat) → Prop
  | .error _ => a.BindSafe pt pt.next []
  | .ok (.write ds _) => a.BindSafe pt pt.next ds
  | .ok (.jump b _) => ∀ blk, Ssa.blockOf p pt.func b = some blk →
      a.BindSafe pt ⟨pt.func, b, 0⟩ blk.params
  | .ok (.call f _ r) =>
    (∀ blk, Ssa.blockOf p f 0 = some blk → a.Protects ⟨f, 0, 0⟩ blk.params) ∧
      ∀ ds exc, r = some (ds, exc) → ResumeOK p a pt.next ds exc ∧
        ∀ x, Saved p a pt.next ds exc x → a.live pt x
  | _ => True

/-- The allocation certificate is the dataflow and nonclobber contract of the reference
lowering. Its obligations involve operand sets, live sets and location equality. -/
structure Checked (p : Ssa.Program) (a : Layout) : Prop where
  liveDistinct : ∀ pt x y, a.live pt x → a.live pt y → a.place pt.func x = a.place pt.func y → x = y
  operandsLive : ∀ pt c, codeAt p pt = some c → ∀ x ∈ operands c, a.live pt x
  effects : ∀ pt c, codeAt p pt = some c → ∀ env : Ssa.Env, EffectOK p a pt (eval env c)

def Agrees (loc : Ssa.ValId → Loc) (need : Ssa.ValId → Prop)
    (env : Ssa.Env) (bank : Bank Loc) : Prop :=
  ∀ x, need x → bank (loc x) = env x

def FramePoint (f : Ssa.Frame) : Point := ⟨f.func, f.block, f.ip⟩

structure FrameRel (p : Ssa.Program) (a : Layout) (f : Ssa.Frame) (m : Frame) : Prop where
  point : m.resume = FramePoint f
  dsts : m.dsts = f.dsts.map (a.place f.func)
  exc : m.exc = f.exc
  safe : ResumeOK p a (FramePoint f) f.dsts f.exc
  saved : Agrees (a.place f.func) (Saved p a (FramePoint f) f.dsts f.exc) f.env m.bank

inductive StackRel (p : Ssa.Program) (a : Layout) : List Ssa.Frame → List Frame → Prop where
  | nil : StackRel p a [] []
  | cons {f m fs ms} : FrameRel p a f m → StackRel p a fs ms → StackRel p a (f :: fs) (m :: ms)

structure Rel (p : Ssa.Program) (a : Layout) (s : Ssa.State) (m : State) : Prop where
  point : m.point = SsaPoint s
  live : Agrees (a.place s.func) (a.live (SsaPoint s)) s.env m.bank
  stack : StackRel p a s.stack m.stack
  reds : m.redsLeft = s.reds

theorem write_agrees {a : Layout} {pt : Point} {env env' : Ssa.Env} {bank : Bank Loc}
    {ds : List Nat} {vs : List Val} (h : Ssa.setVs env ds vs = some env')
    (hh : ∀ x, a.live pt x → x ∉ ds → bank (a.place pt.func x) = env x)
    (hn : a.Protects pt ds) :
    ∃ bank', writeMany bank (ds.map (a.place pt.func)) vs = some bank' ∧
      Agrees (a.place pt.func) (a.live pt) env' bank' :=
  writeMany_map _ (by simpa only [writeMany_ssa] using h) hh hn

end BeamcProofs.Sim.SsaToMach
