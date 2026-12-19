import BeamcProofs.Top.BootEntryNarrow

/-! # `BOOT-EXPORT` and `BOOT-ENTRY` for every certified run

The `GeneralObligations` fields `bootExported` and `exportsEntered`, from the narrow theorems
(`BootExportNarrow.bootExported_narrow`, `BootEntryNarrow.exportsEntered_narrow`):

* `bootAtEntries` comes from the loader model (`model.Boots pc`,
  `NativeModel.BootsAtExports.boot_at_entries`);
* the core's function ids are distinct on a certified run (`BootEntryNarrow.coreIdsUnique`);
* LINK-NAMES and the BIF-first table (`LoadsImage.bifTable`, R-RT-BIFTABLE) are the statements'
  premises, which `openObligations_general` passes from the headline (`names`, `env.bifTable`). -/

namespace BeamcProofs.Top.General

open BeamcProofs.Top

/-- **`BOOT-EXPORT`** (`Stmt.bootExported`, proved): a process the loader boots from a certified
object starts in the source. -/
theorem bootExported_all : Stmt.bootExported := by
  intro World isa model prod raw target witness st img obj pc bm _ run agrees booting names bifTable
  obtain ⟨_, _, _, _, _, boots⟩ := booting
  exact BootExportNarrow.bootExported_narrow BootEntryNarrow.coreIdsUnique World isa model prod raw
    target witness st img obj bm run agrees boots.boot_at_entries names bifTable

/-- **`BOOT-ENTRY`** (`Stmt.exportsEntered`, proved): every export of the source program of a
certified run has an entry in the loaded object's export table. -/
theorem exportsEntered_all : Stmt.exportsEntered := by
  intro World isa model prod raw target witness st img obj bm _ run agrees names bifTable
  exact BootEntryNarrow.exportsEntered_narrow World prod raw target witness st img obj model.link bm run
    agrees names bifTable

end BeamcProofs.Top.General
