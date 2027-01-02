"""Keep the generated safepoint/live-root checker (`lower_rt::stackmap_check`) and the
`lower_rt` items that no earlier slice extracts. `Safepoint` / `LowFunction` come from
`Mach/Types.lean`, which itself imports `LowerRt/Funs.lean`, so this file sits after Mach."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from project_common import EXTERNAL

# `lower_rt` items outside `stackmap_check` that only this file extracts: the
# `lower_program` call tree not covered by the earlier LowerRt / Opt / Mach slices.
EXTRA = [
    "lower_rt.bs_create_bin_well_formed",
    "lower_rt.bs_create_bin_well_formed_loop",
    "lower_rt.bs_create_bin_well_formed_loop.body",
    "lower_rt.bs_segment_args",
    "lower_rt.compute_safepoints_w",
    "lower_rt.compute_safepoints_w_loop0",
    "lower_rt.compute_safepoints_w_loop0.body",
    "lower_rt.compute_safepoints_w_loop0_loop0",
    "lower_rt.compute_safepoints_w_loop0_loop0.body",
    "lower_rt.compute_safepoints_w_loop0_loop0_loop0",
    "lower_rt.compute_safepoints_w_loop0_loop0_loop0.body",
    "lower_rt.compute_safepoints_w_loop0_loop1",
    "lower_rt.compute_safepoints_w_loop0_loop1.body",
    "lower_rt.entry_charges",
    "lower_rt.find_atom_id",
    "lower_rt.find_atom_id_loop",
    "lower_rt.find_atom_id_loop.body",
    "lower_rt.gc_root_kind",
    "lower_rt.has_wide_ops",
    "lower_rt.has_wide_ops_loop0",
    "lower_rt.has_wide_ops_loop0.body",
    "lower_rt.has_wide_ops_loop0_loop0",
    "lower_rt.has_wide_ops_loop0_loop0.body",
    "lower_rt.instr_is_wide",
    "lower_rt.instr_may_collect",
    "lower_rt.literal_placement.sink",
    "lower_rt.low_program_from",
    "lower_rt.low_program_from_loop",
    "lower_rt.low_program_from_loop.body",
    "lower_rt.lower_function_with_atom_mode",
    "lower_rt.lower_program",
    "lower_rt.lower_program_mode",
    "lower_rt.lower_program_mode_loop",
    "lower_rt.lower_program_mode_loop.body",
    "lower_rt.lower_split_function_mode",
    "lower_rt.new_term_val",
    "lower_rt.program_all_atom_id",
    "lower_rt.rebuild_heap_checks",
    "lower_rt.roots_of",
    "lower_rt.roots_of_loop",
    "lower_rt.roots_of_loop.body",
    "lower_rt.split_bs_create_bin",
    "lower_rt.split_bs_create_bin_loop0",
    "lower_rt.split_bs_create_bin_loop0.body",
    "lower_rt.split_bs_create_bin_loop1",
    "lower_rt.split_bs_create_bin_loop1.body",
    "lower_rt.split_bs_create_bin_loop1_loop0",
    "lower_rt.split_bs_create_bin_loop1_loop0.body",
    "lower_rt.split_map_get_elements",
    "lower_rt.split_map_get_elements_loop0",
    "lower_rt.split_map_get_elements_loop0.body",
    "lower_rt.split_map_get_elements_loop1",
    "lower_rt.split_map_get_elements_loop1.body",
    "lower_rt.push_map_get_chunk",
    "lower_rt.push_map_get_chunk_loop",
    "lower_rt.push_map_get_chunk_loop.body",
    "lower_rt.split_map_put",
    "lower_rt.split_map_put_loop0",
    "lower_rt.split_map_put_loop0.body",
    "lower_rt.split_map_put_loop0_loop0",
    "lower_rt.split_map_put_loop0_loop0.body",
    "lower_rt.split_put_record",
    "lower_rt.split_put_record_loop0",
    "lower_rt.split_put_record_loop0.body",
    "lower_rt.split_put_record_loop0_loop0",
    "lower_rt.split_put_record_loop0_loop0.body",
    "lower_rt.split_update_record",
    "lower_rt.split_update_record_loop0",
    "lower_rt.split_update_record_loop0.body",
    "lower_rt.split_update_record_loop0_loop0",
    "lower_rt.split_update_record_loop0_loop0.body",
    "lower_rt.split_wide_instr",
    "lower_rt.split_wide_ops",
    "lower_rt.split_wide_ops_loop0",
    "lower_rt.split_wide_ops_loop0.body",
    "lower_rt.split_wide_ops_loop0_loop0",
    "lower_rt.split_wide_ops_loop0_loop0.body",
    "lower_rt.term_safepoint_count",
    "lower_rt.prim_unaliased",
    "lower_rt.prim_unaliased_loop0",
    "lower_rt.prim_unaliased_loop0.body",
    "lower_rt.prim_unaliased_loop0_loop0",
    "lower_rt.prim_unaliased_loop0_loop0.body",
    "lower_rt.prim_unaliased_loop0_loop1",
    "lower_rt.prim_unaliased_loop0_loop1.body",
    "lower_rt.prims_unaliased",
    "lower_rt.prims_unaliased_loop0",
    "lower_rt.prims_unaliased_loop0.body",
    "lower_rt.prims_unaliased_loop0_loop0",
    "lower_rt.prims_unaliased_loop0_loop0.body",
]

# The certified split (stage 101, Route B): `split_wide_ops_checked` and the check of each split
# row (`split_chunks_ok`), with their loops, and the scan that no wide failure edge enters an
# exception landing (`wide_fails_plain`).
CHECKED_SPLIT = [
    "lower_rt.split_wide_ops_checked",
    "lower_rt.types_extend",
    "lower_rt.fresh_terms",
    "lower_rt.same_fail",
    "lower_rt.map_put_kind",
    "lower_rt.split_chunks_ok",
    "lower_rt.chain_dst_ok",
    "lower_rt.map_put_chain_ok",
    "lower_rt.update_record_chain_ok",
    "lower_rt.map_get_row",
    "lower_rt.map_get_dsts_ok",
    "lower_rt.map_get_chunks_ok",
    "lower_rt.wide_fails_plain",
    "lower_rt.block_plain",
    "lower_rt.is_runtime_check",
    "lower_rt.is_landing",
    "lower_rt.is_split_kind",
    "lower_rt.split_kind_fail",
    "lower_rt.export_rows_arity",
    "lower_rt.exports_fit_mode",
]


def chunks_of(path, namespace, end):
    header, body = path.read_text().split(namespace, 1)
    assert body.endswith(end)
    return header, [c for c in re.split(r"(?=^/-- \[)", body.removesuffix(end), flags=re.M) if c.strip()]


def name_of(chunk, kinds):
    match = re.search(rf"^(?:@\[[^\n]+\] )?(?:{kinds}) ([^\s]+)", chunk, re.M)
    assert match, chunk
    return match[1]


def clean(chunk):
    # `beamc_core` is not opened (its `CompileError` would clash with Opt's): qualify `abi`.
    chunk = re.sub(r"(?<![\w.])abi\.", "beamc_core.abi.", chunk)
    return "\n".join(line.rstrip() for line in chunk.rstrip().splitlines())


def keep(name):
    # `build_mode` (stage ids, `stage_proven`) is read by the `_mode` lowering functions and
    # extracted by no earlier slice. `ssa.prim_may_collect` (and its opcode helpers/constants)
    # is reached only by `lower_rt.instr_may_collect` and extracted by neither Opt nor Mach.
    return (name.startswith("lower_rt.stackmap_check.") or name.startswith("build_mode.")
            or name in EXTRA
            or name in ("ssa.prim_may_collect", "ssa.prim_opcode_may_collect", "ssa.prim_opcode")
            or name.startswith("ssa.PRIM_")
            or any(name == f or name.startswith(f + "_loop") for f in CHECKED_SPLIT))


def main():
    generated = Path(sys.argv[1])
    output = Path(sys.argv[2])
    namespace = "namespace BeamcCore.LowerRt\n\n"
    end = "end BeamcCore.LowerRt\n"
    stubs = EXTERNAL.findall((generated / "FunsExternal_Template.lean").read_text())
    # The stubs are only reached by code that earlier slices extract (and model).
    assert set(stubs) <= {
        "core.option.Option.Insts.CoreCloneClone.clone",
        "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
        "core.slice.Slice.sort_unstable",
        "TupleWVUT.Insts.CoreCmpOrd.cmp",
        "TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp",
        "TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne",
        "TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq",
        "alloc.string.String.Insts.CoreCloneClone.clone",
        "alloc.string.String.Insts.CoreCmpPartialEqStr.eq",
        "alloc.string.String.Insts.CoreCmpPartialEqStr.ne",
        "alloc.string.String.Insts.CoreConvertFromShared0Str.from",
        "alloc.vec.Vec.clear",
        "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter",
    }, stubs
    _, types = chunks_of(generated / "Types.lean", namespace, end)
    selected = [clean(c) for c in types if keep(name_of(c, "structure|inductive|def"))]
    header, functions = chunks_of(generated / "Funs.lean", namespace, end)
    kept = set()
    for chunk in functions:
        name = name_of(chunk, "def|impl_def|instance")
        if keep(name):
            kept.add(name)
            selected.append(clean(chunk))
    assert "lower_rt.stackmap_check.verify_lower_rt" in kept and set(EXTRA) <= kept, kept
    assert {"ssa.prim_may_collect", "ssa.prim_opcode_may_collect", "ssa.prim_opcode"} <= kept, kept
    assert set(CHECKED_SPLIT) <= kept, set(CHECKED_SPLIT) - kept
    # `find_atom_id` compares atoms with the `String == str` model of `Opt/FunsExternal.lean`.
    modeled = {"alloc.string.String.Insts.CoreCmpPartialEqStr.eq"}
    for stub in set(stubs) - modeled:
        used = re.compile(r"(?<![\w.])" + re.escape(stub) + r"(?![\w.])")
        assert not any(used.search(chunk) for chunk in selected), stub
    imports = "public import BeamcCore.LowerRt.Types\npublic import BeamcCore.LowerRt.FunsExternal\n"
    assert header.count(imports) == 1
    header = header.replace(imports, "public import BeamcCore.Mach.Funs\npublic import BeamcCore.LowerRt.Shape\n")
    header = header.split("/- You can remove the following line", 1)[0]
    output.write_text(
        header + namespace + "open BeamcCore.Opt BeamcCore.Mach\n\n" +
        "\n\n".join(selected) + "\n\n" + end
    )


if __name__ == "__main__":
    main()
