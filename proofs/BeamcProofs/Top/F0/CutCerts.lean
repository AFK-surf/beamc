import BeamcProofs.Top.F0.RunData

/-!
# The CUT certificates of the F0 sample (x86-64)

One certificate per selected function of `stF0.mach` (`tests/fixtures/f0/f0.beam`), as the producer
(`beamc_oracle::cut_cert::cert_for`) gives them for that program. The producer is not trusted: what the certificates are
worth is `CutAccepted.accepted_f0`, the extracted checker's acceptance, evaluated by the kernel.
-/

namespace BeamcProofs.Top.F0.CutCerts

open Aeneas Aeneas.Std
open BeamcProofs.Top.F0.RunData (vec slice)

set_option maxRecDepth 100000

/-- Function 0's certificate. -/
def cert0 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32,
    0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec
    []) (vec []))]) (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec [])
    (vec []) (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec
    [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))])
    (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))])
    (vec [1#u32]))

/-- Function 1's certificate. -/
def cert1 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [0#u32]) (vec [0#u32, 1#u32]) (vec [0#u32,
    0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec
    [0#u32]) (vec [1#u32]) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec
    []))]) (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg
    3#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec
    [(9#u32, 3#u32)]) (vec []) (vec []) 4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 2#u32
    true)]) (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec [(15#u32, 3#u32)]) (vec []) (vec [])
    4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 2#u32 false)]) (vec []))]) (vec [1#u32]))

/-- Function 2's certificate. -/
def cert2 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32,
    0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec
    []) (vec []))]) (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec [])
    (vec []) (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec
    [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec
    [(9#u32, 3#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))]) (vec [1#u32]))

/-- The certificates of `stF0.mach`. -/
def certsF0 : Slice BeamcCore.Opt.certfmt.Cert := slice [cert0, cert1, cert2]

end BeamcProofs.Top.F0.CutCerts
