#!/usr/bin/env python3
"""Compare the native, WASI and reactor executions of the same BEAM files.

Requires Node 24, an OTP 29 erlc for the deep fixture and both Rust Wasm
targets. Static NIF coverage also needs Clang and llvm-ar. For the quick loop, reuse built archives and run e.g.
  python3 scripts/test-beamc-wasm.py --no-build --case 'e2e*arith*'
The corpus exercises each stress flag, all three flags together, a seeded schedule, and forced
direct-tier budget rewinds. The million-frame fixture skips forced GC. Native-only assertions remain in
the Rust tests.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, replace
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Optional

from wasm_corpus_pool import CorpusPool


ROOT = Path(__file__).resolve().parent.parent
TESTS = ROOT / "crates/beamc-driver/tests"
E2E = TESTS / "e2e_fixtures"
CLBG = TESTS / "clbg_fixtures"
FLOAT = TESTS / "float_fixtures"
BEAMS = ROOT / "tests/fixtures"
WASM_TARGETS = ("wasm32-wasip1", "wasm32-unknown-unknown")
MODES = ("normal", "gc", "reds", "stack", "triple", "schedule", "min-budget", "cps")
CLBG_SIZE_TASKS = ("binarytrees", "fannkuchredux", "fasta", "mandelbrot", "nbody",
                   "pidigits", "spectralnorm")
HOST = ROOT / "scripts/run-wasm-corpus.mjs"


@dataclass(frozen=True)
class Invocation:
    args: tuple = ()
    expected: Optional[Path] = None


@dataclass(frozen=True)
class Case:
    suite: str
    test: str
    entry: str
    beams: tuple
    name: str = ""
    equivalent_tests: tuple = ()
    flags: tuple = ()
    invocations: tuple = (Invocation(),)
    status: int = 0
    error_text: bytes = b""
    modes: tuple = MODES
    link_extra: tuple = ()

    @property
    def label(self):
        return self.name or self.test


def e2e(test, module, paths=(), **options):
    paths = paths or (f"{module}.beam",)
    entry = options.pop("entry", f"{module}:main/0")
    return Case("e2e_beamrt", test, entry, tuple(E2E / p for p in paths), **options)


ARITH = (BEAMS / "arith.beam", "e2e_arith.beam")
DATA = (BEAMS / "data_ops.beam", "e2e_data.beam", "otp29_lists.beam")
NO_OPT = ("--no-opt",)
E2E_CASES = [
    e2e("e2e_process_memory_grows_with_owned_heap", "process_memory"),
    e2e("e2e_user_io_ignores_exit_signals_other_than_kill", "e2e_user_exit_signals"),
    e2e("e2e_admitted_builtins_answer_the_same_after_an_early_drain", "e2e_fetch_local"),
    e2e("e2e_a_decoded_fun_without_the_programs_uniq_is_badfun", "e2e_newfun_etf"),
    e2e("e2e_min_bin_vheap_size", "min_bin_vheap_size"),
    e2e("e2e_dead_binaries_are_collected_at_the_next_construction", "dead_binaries"),
    e2e("e2e_ram_file_driver", "ram_file_driver"),
    e2e("e2e_large_heaps_are_collected_in_turns", "large_collections"),
    e2e("e2e_process_max_heap_size", "process_max_heap"),
    e2e("e2e_legacy_system_monitor", "system_monitor", ("system_monitor.beam", "otp29_lists.beam")),
    e2e("e2e_linked_module_reflection", "module_reflection"),
    e2e("e2e_local_fun_identity_across_linked_modules", "local_fun_identity",
        ("local_fun_identity.beam", "local_fun_neighbor.beam")),
    e2e("e2e_closed_world_code_registry_precedes_linked_code_server_calls", "code_registry_probe",
        ("code_registry/code_registry_probe.beam", "code_registry/code.beam")),
    e2e("e2e_dynamic_apply_precedes_linked_preload_exports", "apply_dispatch_probe",
        ("apply_dispatch/apply_dispatch_probe.beam", "apply_dispatch/erlang.beam")),
    e2e("e2e_hibernate_with_otp_preloaded_erlang", "hibernate_probe",
        ("preloaded_overrides/hibernate_probe.beam", "preloaded_overrides/erlang.beam")),
    e2e("e2e_spawn_apply_enters_the_export_with_otp_preloaded_erlang", "spawn_apply_probe",
        ("preloaded_overrides/spawn_apply_probe.beam", "preloaded_overrides/erlang.beam"),
        invocations=(Invocation(expected=E2E / "preloaded_overrides/spawn_apply_probe.expected"),)),
    e2e("e2e_bif_arguments_answer_as_otp", "e2e_bif_arguments",
        invocations=(Invocation(expected=E2E / "e2e_bif_arguments.expected"),)),
    e2e("e2e_unicode_chardata_answers_as_otp", "e2e_unicode_chardata",
        invocations=(Invocation(expected=E2E / "e2e_unicode_chardata.expected"),),
        modes=("normal", "reds", "stack", "min-budget", "cps")),
    e2e("e2e_unicode_chardata_answers_as_otp", "e2e_unicode_chardata", name="e2e_unicode_chardata_gc",
        entry="e2e_unicode_chardata:main/1", invocations=(Invocation(args=("gc",)),), modes=("gc", "triple")),
    e2e("e2e_the_emulators_atoms_exist", "e2e_existing_atoms",
        invocations=(Invocation(expected=E2E / "e2e_existing_atoms.expected"),)),
    # It says whether another process ran during a call, so not where the host has a slice end early
    # ("reds", "triple", "schedule"); "gc" would copy lists of 200,000 at every allocation.
    e2e("e2e_wide_tuples_are_copied_in_turns_from_any_call", "e2e_wide_tuples",
        invocations=(Invocation(expected=E2E / "e2e_wide_tuples.expected"),),
        modes=("normal", "stack", "min-budget", "cps")),
    e2e("e2e_large_terms_are_compared_by_compiled_code", "e2e_large_terms",
        invocations=(Invocation(expected=E2E / "e2e_large_terms.expected"),),
        modes=("normal", "stack", "min-budget", "cps")),
    e2e("e2e_large_terms_are_compared_in_turns", "e2e_large_terms_turns",
        ("e2e_large_terms_turns.beam", "e2e_large_terms.beam"),
        invocations=(Invocation(expected=E2E / "e2e_large_terms_turns.expected"),),
        modes=("normal", "stack", "min-budget", "cps")),
    # The fixture builds tens of thousands of binaries and checks delivery and cancellation.
    e2e("cooperative_copy_publishes_to_the_current_name_and_preserves_spawn_replies",
        "cooperative_copy", ("cooperative_copy.erl",), modes=("normal", "cps")),
    e2e("e2e_ets_arguments_answer_as_otp", "e2e_ets_arguments",
        invocations=(Invocation(expected=E2E / "e2e_ets_arguments.expected"),)),
    e2e("e2e_process_bifs_answer_as_otp", "e2e_process_bifs",
        invocations=(Invocation(expected=E2E / "e2e_process_bifs.expected"),),
        # `group_leader_mutual` counts on neither process ending before the other's last call.
        modes=tuple(mode for mode in MODES if mode != "schedule")),
    e2e("e2e_process_info_items_answer_as_otp", "e2e_process_info_items",
        invocations=(Invocation(expected=E2E / "e2e_process_info_items.expected"),)),
    e2e("e2e_copy_shared_orders_the_keys_of_literal_maps", "e2e_copy_shared_literals",
        invocations=(Invocation(expected=E2E / "e2e_copy_shared_literals.expected"),)),
    e2e("e2e_invalid_receive_timeouts_fail_as_otp", "e2e_timeout_value",
        invocations=(Invocation(expected=E2E / "e2e_timeout_value.expected"),)),
    e2e("e2e_counters_mix_static_and_dynamic_calls_with_otp_module", "counter_dispatch_probe",
        ("preloaded_overrides/counter_dispatch_probe.beam", "preloaded_overrides/counters.beam")),
    e2e("e2e_isatty_with_otp_prim_tty", "tty_dispatch_probe",
        ("preloaded_overrides/tty_dispatch_probe.beam", "preloaded_overrides/prim_tty.beam")),
    e2e("e2e_arith_fib_loops_bignums_and_exceptions", "e2e_arith", ARITH,
        equivalent_tests=("e2e_beamc_cli_emits_standalone_executable",)),
    e2e("e2e_arith_without_oracle_witnesses", "e2e_arith", ARITH, flags=NO_OPT),
    e2e("e2e_data_ops_tuples_lists_maps_binaries_and_gc", "e2e_data", DATA,
        equivalent_tests=("e2e_cas_assisted_multi_module_compile_links_and_runs",)),
    e2e("e2e_proc_ring_spawn_messages_and_selective_receive", "e2e_ring",
        (BEAMS / "proc_ring.beam", "e2e_ring.beam", "otp29_lists.beam")),
    e2e("e2e_native_records_eep79", "e2e_rec", (BEAMS / "native_rec.beam", "e2e_rec.beam")),
    e2e("e2e_bs_default_size_is_the_literal_operand_only", "e2e_bs_default_size"),
    e2e("e2e_bs_get_binary2_all_is_the_tail", "e2e_bs_get_all"),
    e2e("e2e_native_record_identity_and_reference_forms", "e2e_nrec",
        ("e2e_nrec_a.beam", "e2e_nrec.beam")),
    e2e("e2e_native_record_literals_keep_their_own_exported_flag", "e2e_nrec_lit",
        ("e2e_nrec_a.beam", "e2e_nrec_lit_terms.beam", "e2e_nrec_lit.beam"),
        invocations=(Invocation(expected=E2E / "e2e_nrec_lit.expected"),)),
    e2e("e2e_system_logger_receives_emulator_process_errors", "system_logger_flag"),
    e2e("e2e_message_queue_data_survives_storage_changes_and_gc", "message_queue_data"),
    e2e("e2e_spawn_opt_installs_tagged_monitors_and_aliases", "spawn_monitor_options"),
    e2e("e2e_monitor_registered_name_on_the_local_node", "local_name_monitor"),
    e2e("e2e_concurrent_persistent_term_slabs", "persistent_term_slabs"),
    e2e("e2e_system_info_scheduler_id_is_the_running_scheduler", "scheduler_id",
        ("scheduler_id.beam", "otp29_lists.beam")),
    e2e("e2e_l4h_sandbox_gleam_modules_and_otp29_bifs_match_erl", "e2e_l4h",
        ("e2e_l4h.beam", "otp29_lists.beam", *sorted((E2E / "l4h").glob("*.beam"))),
        flags=NO_OPT, invocations=(Invocation(expected=E2E / "e2e_l4h.expected"),)),
    e2e("e2e_l4h_sandbox_f2_sbx_config_match_erl", "e2e_l4h_f2",
        ("e2e_l4h_f2.beam", "otp29_lists.beam", *sorted((E2E / "l4h").glob("*.beam")),
         *sorted((E2E / "l4h_f2").glob("*.beam"))),
        flags=NO_OPT, invocations=(Invocation(expected=E2E / "e2e_l4h_f2.expected"),)),
    e2e("e2e_magic_resource_is_reference", "e2e_magic_reference", flags=NO_OPT),
    e2e("e2e_apply_non_atom_operands_survive_gc", "e2e_apply_operand_gc", flags=NO_OPT,
        invocations=(Invocation(expected=E2E / "e2e_apply_operand_gc.expected"),)),
    e2e("e2e_apply_long_argument_lists_follow_otp", "e2e_apply_long_args", flags=NO_OPT,
        invocations=(Invocation(expected=E2E / "e2e_apply_long_args.expected"),)),
    e2e("e2e_runtime_allocations_are_collected_at_reduction_yields", "e2e_map_loop_gc"),
    e2e("e2e_standalone_control_bifs_do_not_require_nif_exports", "e2e_family_controls"),
    e2e("e2e_backtrace_depth_bounds_exception_stacktraces", "e2e_backtrace_depth"),
    e2e("e2e_entry_stubs_preserve_indirect_calls_and_on_load", "entry_stubs", flags=NO_OPT),
    e2e("e2e_embedded_priv_files_are_read_from_the_executable", "beamc_embedded_files",
        ("embedded_files/beamc_embedded_files.beam", "embedded_files/otp/prim_file.beam",
         "embedded_files/otp/prim_buffer.beam", "static_nif_app/otp/filename.beam",
         CLBG / "otp29/lists.beam"),
        entry="beamc_embedded_files:virtual/0",
        flags=("--embed", f"beamc_files_app/priv={E2E / 'embedded_files/priv'}")),
    e2e("e2e_uncaught_exception_exits_nonzero_with_reason", "e2e_crash",
        (BEAMS / "arith.beam", "e2e_crash.beam"), status=1,
        error_text=b"init process exited: {function_clause,[{arith,fib,1,"),
    e2e("e2e_entry_with_argv_and_system_bifs", "e2e_argv", entry="e2e_argv:main/1",
        invocations=(Invocation(("foo", "bar baz")),)),
    e2e("e2e_persistent_term_get_raises_badarg_for_absent_key", "persistent_term_missing_key"),
    e2e("e2e_cmp_thunk_matches_otp_across_all_boundaries", "e2e_cmp_thunk"),
    e2e("e2e_user_io_stack_exhaustion_ends_only_the_io_server", "e2e_user_io_stack",
        modes=("normal", "reds", "stack", "min-budget", "cps")),
    e2e("e2e_stack_exhaustion_is_uncatchable_system_limit", "e2e_wasm_stack_exhaust",
        modes=("normal", "reds", "min-budget", "cps")),
]

for test, module, inputs in [
    ("e2e_wide_bitstring_match_sizes_take_the_failure_edge", "e2e_wide_bs", ()),
    ("e2e_bs_ensure_at_least_subtracts_bits_before_unit_check", "e2e_bs_ensure_at_least", ()),
    ("e2e_bnot_at_the_bignum_limit_takes_the_failure_edge", "e2e_bnot_limit", ()),
    ("e2e_raw_dense_switch_keeps_the_jump_table_index", "e2e_raw_dense_switch", ()),
    ("e2e_clauseless_receive_sleep_ignores_messages", "e2e_recv_sleep", ()),
    ("e2e_f2_more_than_16_x_registers_match_erl", "e2e_f2", ("e2e_f2.beam", "otp29_lists.beam")),
]:
    for flags in ((), NO_OPT):
        E2E_CASES.append(e2e(test, module, inputs, flags=flags, name=test + ("_no_opt" if flags else "")))

for flags in ((), NO_OPT):
    test = "e2e_a_wait_without_a_scan_is_woken_by_new_messages_alone"
    E2E_CASES.append(e2e(test, "e2e_recv_wake", ("e2e_recv_wake.beam", "e2e_recv_wake_loop.beam"),
                         flags=flags, name=test + ("_no_opt" if flags else ""),
                         invocations=(Invocation(expected=E2E / "e2e_recv_wake.expected"),)))

for flags in ((), NO_OPT):
    test = "e2e_a_process_with_unmatched_messages_is_waiting"
    E2E_CASES.append(e2e(test, "e2e_process_status", ("e2e_process_status.beam",),
                         flags=flags, name=test + ("_no_opt" if flags else ""),
                         invocations=(Invocation(expected=E2E / "e2e_process_status.expected"),)))

for version in ("v1", "v2"):
    test = "e2e_cli_executable_cache_hits_only_on_identical_inputs"
    E2E_CASES.append(e2e(test, "e2e_cache_const", (f"cache_const/{version}/e2e_cache_const.beam",),
                         name=f"{test}_{version}"))

for module in ("re_static", "re_apply", "re_list_to_atom", "re_binary_to_term", "re_attr",
               "none", "ets_static", "file_apply", "ets_file_attr", "ets_literal"):
    module = f"e2e_family_{module}"
    E2E_CASES.append(e2e("e2e_bif_families_link_only_when_the_program_can_reach_them", module, name=module))


def float_case(test, module, directory=FLOAT, flags=()):
    beams = (directory / f"{module}.beam",) + tuple(
        CLBG / f"{name}.beam" for name in
        ("otp29/lists", "otp29/io_lib", "otp29/io_lib_format", "shim/io", "shim/file", "shim/rpc", "shim/clbg_stdin")
    )
    return Case("float_opt", test, f"{module}:main/1", beams,
                name=f"float_{module}" + ("_no_opt" if flags else ""), flags=flags,
                invocations=(Invocation(("1",), directory / f"{module}.out"),))


FLOAT_CASES = [float_case(test, module) for test, module in [
    ("float_opt_e2e_matches_otp", "float_opt"),
    ("t10a_inline_trunc_e2e_matches_otp", "trunc_bif"),
    ("t9a_inline_bif_e2e_matches_otp", "inline_bif"),
    ("t11c_float_trunc_e2e_matches_otp", "float_trunc"),
    ("t12a_bitwise_bif_e2e_matches_otp", "bitwise_bif"),
    ("t12a_float_chain_e2e_matches_otp", "float_chain"),
    ("t12a_bs_var_size_web_e2e_matches_otp", "bs_var"),
    ("t9a_bs_web_escape_mark_survives_union", "bs_web"),
    ("float_segments_round_as_otp", "float_seg"),
    ("bit_syntax_sizes_match_otp", "bs_size"),
    ("bignum_size_limit_matches_otp", "big_limit"),
]]
FLOAT_CASES += [float_case("t10a_eex_like_and_wide_ops_e2e_match_otp", module, TESTS / "t10a_fixtures", flags)
                for module in ("eex_like", "wide_ops") for flags in ((), NO_OPT)]


def clbg_case(task, n, test=None, expected=True):
    otp = ["lists", "io_lib", "io_lib_format", "io_real"]
    if task in ("fannkuchredux", "rt_probe"):
        otp += ["io_lib_pretty", "epp"]
    beams = [CLBG / ("probe/rt_probe.beam" if task == "rt_probe" else f"{task}.beam")]
    beams += [CLBG / f"otp29/{module}.beam" for module in otp]
    if task == "binarytrees":
        beams.append(CLBG / "shim/rpc.beam")
    args = (Invocation((n,), CLBG / f"expected/{task}.out" if expected else None),)
    if task == "rt_probe":
        args = tuple(Invocation((mode,), CLBG / f"probe/{mode}.out")
                     for mode in ("late", "chain", "stuck", "undef", "st"))
    return Case("clbg", test or f"clbg_{task}", f"{task}:main/1", tuple(beams), invocations=args)


CLBG_CASES = [clbg_case(task, n) for task, n in [
    ("binarytrees", "10"), ("fannkuchredux", "7"), ("fasta", "1000"),
    ("mandelbrot", "200"), ("nbody", "1000"), ("pidigits", "30"), ("spectralnorm", "100"),
]]
CLBG_CASES += [
    clbg_case("mandelbrot", "1600", "clbg_mandelbrot_trapping_bifs_under_gc_pressure", expected=False),
    clbg_case("rt_probe", "", "clbg_runtime_probe"),
]

# Record each excluded Rust test, or parts of a test with comparable subcases.
# Inputs requiring OS resources cannot be replaced while claiming the same BEAM.
SKIPS = {
    "e2e_beamrt": {
        "e2e_check_io_reports_the_inherited_file_descriptor_limit": "OS RLIMIT_NOFILE",
        "e2e_user_io_restarted_user_refuses_input": (
            "OS stdin pipe written while the program runs; the Wasm user server has no stdin port"),
        "e2e_executable_arguments_precede_linked_init_server_calls": "on-disk OTP release and ERTS bindir",
        "e2e_dynamic_so_nif_loaded_and_called_from_compiled_beam": "dynamic NIF",
        "e2e_nif_load_preserves_module_across_optimized_calls": "dynamic NIF",
        "e2e_dynamic_nif_load_preserves_module_across_optimized_calls": "dynamic NIF",
        "e2e_nif_start_direct_local_call_and_dirty_nifs": "dynamic and dirty NIF",
        "e2e_beamc_cli_native_lld_packs_relative_relocations": "native ELF DT_RELR inspection",
        "e2e_link_extra_can_reference_cabi_wrapper": "native C ABI wrapper and linked harness",
        "e2e_port_signals_are_otps": "ports that run a program",
        "e2e_port_says_the_exit_status_before_eof": "ports that run a program",
        "e2e_inet_gethost_of_the_release_tree_is_served_by_the_runtime": "OS resolver port and release tree",
        "embed_collects_regular_files_and_refuses_what_leaves_the_directory": "host bundle builder API, no executable",
        "bundle_tree_is_laid_out_as_an_otp_release": "native bundle builder API, no executable",
        "bundle_tree_carries_the_applications_a_boot_script_loads": "native bundle builder API, no executable",
        "on_load_modules_have_their_object_digest_in_the_tree": "host object digest inspection, no executable",
        "only_applications_with_a_module_among_the_inputs_are_compiled_in": "host release builder API, no executable",
        "bundle_descriptor_lists_static_nifs_and_apps_on_every_target": "native object and static NIF inspection",
        "entry_stub_modes_share_function_cache_with_distinct_program_objects": "native machine cache and object inspection",
        "e2e_temp_dir_reclaims_on_drop_and_panic": "Rust TempDir helper, no BEAM input",
        "e2e_inline_bif_fast_paths_and_boundaries": "hand-built SSA, no BEAM input",
        "standalone_os_signal_default_and_lifecycle": "OS signals and external OS processes",
        "csr_gc_yield_tailcall_and_exception_e2e": "native register allocation and hand-built SSA",
        "e2e_int_bitwise_unbox_spec_and_edge_cases": "hand-built SSA, no BEAM input",
        "e2e_dead_binaries_keep_the_resident_set_bounded": "native resident set size of the OS process",
        "dead_binaries_construction_keeps_a_root_in_a_callee_saved_register": "native register allocation and stack maps",
    },
    "float_opt": {
        test: "native code generation or SSA inspection, no comparative BEAM execution"
        for test in (
            "box_unbox_cancellation_and_literals", "loop_carried_f64_phi", "f64_dual_abi_param_and_return",
            "f64_return_witness_must_be_provable", "mach_inlines_float_box_and_unbox",
            "spectralnorm_inner_loops_carry_floats_unboxed", "nbody_boxes_only_tuple_fields",
            "t9a_hot_loops_have_no_main_path_calls", "t9a_mach_selects_hardware_fp_and_inline_bifs",
            "t12a_float_check_elision", "t9a_x86_sse_encodings_match_llvm", "t9a_a64_fp_encodings_and_alu_fusion",
            "t9a_a64_fusion_applies_to_real_code", "dump_task", "t11c_fpr_sets_agree",
            "mach_element_fused_box_preserves_heap_check_for_cold_bignum",
        )
    },
    "clbg": {
        "clbg_knucleotide": "OS stdin group leader",
        "clbg_regexredux": "OS {fd, 0, 1} port consumes stdin",
        "clbg_revcomp": "OS stdin group leader",
        "clbg_bench": "native performance measurement, correctness inputs covered separately",
    },
}
SKIPS["float_opt"]["t9a_inline_bif_e2e_aarch64_qemu"] = "QEMU repeats the same fixtures under native AArch64"
SKIPS["float_opt"]["bignum_list_text_limit_matches_otp"] = (
    "lists of 10^6 characters need more linear memory than either Wasm target's host gives (out of memory "
    "allocating 45623096 bytes on wasm32-wasip1 and wasm32-unknown-unknown); big_limit covers the kernels")
SKIPS["e2e_beamrt"]["aarch64_runs_need_an_aarch64_host"] = "a placeholder for the native AArch64 runs, no fixture"
PARTIAL_SKIPS = {
    "e2e_hibernate_with_otp_preloaded_erlang": "idle CPU is individually bounded, not byte-compared",
    "e2e_standalone_with_static_nif_omits_cabi_wrappers": "native C wrappers and exports; static NIF loading covered",
    "e2e_static_nif_archive_loads_from_the_bundle_without_glue": "native filesystem and priv-dir variants; archive extraction covered",
    "e2e_cas_assisted_multi_module_compile_links_and_runs": "native per-function IRC assertions",
    "e2e_cli_executable_cache_hits_only_on_identical_inputs": "native link flags and archive mtime assertions",
    "e2e_bif_families_link_only_when_the_program_can_reach_them": "dynamic NIF, ELF exports and regexredux stdin",
    "e2e_embedded_priv_files_are_read_from_the_executable": "external OS path, release override and ERL_LIBS variants",
    "e2e_system_info_scheduler_id_is_the_running_scheduler": "multischeduler runs; common one-scheduler path covered",
    "clbg_runtime_probe/gl": "OS stdin group leader",
}


def inventory(cases):
    for suite, excluded in SKIPS.items():
        source = (TESTS / f"{suite}_tests.rs").read_text()
        tests = set(re.findall(r"^#\[test\]\s*(?:#\[.*?\]\s*)*fn (\w+)", source, re.M))
        covered = {test for case in cases if case.suite == suite for test in (case.test, *case.equivalent_tests)}
        unknown = tests ^ (covered | excluded.keys())
        if unknown or covered & excluded.keys():
            raise SystemExit(f"{suite} fixture inventory out of sync: {sorted(unknown | (covered & excluded.keys()))}")
        print(f"{suite}: {len(covered)} comparative / {len(tests)} Rust tests, {len(excluded)} excluded")
        for test, reason in sorted(excluded.items()):
            print(f"  SKIP {test}: {reason}")
    for test, reason in PARTIAL_SKIPS.items():
        print(f"  PARTIAL {test}: {reason}")


def checked(command, **kwargs):
    return subprocess.run(command, cwd=ROOT, check=True, **kwargs)


def cache_dir(scratch, name="cas"):
    """Return the shared CAS directory when BEAMC_TEST_CACHE_DIR is set, else scratch/name."""
    shared = os.environ.get("BEAMC_TEST_CACHE_DIR")
    if shared:
        path = Path(shared)
        path.mkdir(parents=True, exist_ok=True)
        return path
    return scratch / name


def runtime_profile(profile):
    """The Cargo profile of the `libbeamrt.a` that goes with a `profile` compiler: a `release`
    compiler links the `runtime` archive (`release` with `panic = "abort"`, `Cargo.toml`)."""
    return "runtime" if profile == "release" else profile


def runtime_archive(target_dir, target, profile):
    """`libbeamrt.a` of `target` (`native` or `host`: the host's) for a `profile` compiler."""
    under = target_dir if target in ("native", "host") else target_dir / target
    return under / runtime_profile(profile) / "libbeamrt.a"


def build(profile):
    flags = ["--release"] if profile == "release" else []
    archive = ["--profile", "runtime"] if profile == "release" else []
    checked(["cargo", "build", *flags, "-p", "beamc-driver", "-p", "beamc-core",
             "-p", "beamc-wasm-abi"])
    for target in ("native", *WASM_TARGETS):
        triple = [] if target == "native" else ["--target", target]
        checked(["cargo", "build", *archive, "-p", "beamrt-static", *triple])


def generate_abi(scratch, host_build):
    executable = scratch / "abi-header"
    output = scratch / "abi.mjs"
    # Use rustc's LLVM on release archives built with thin LTO. The system
    # linker can carry a different LLVM version (e.g. Xcode's libLTO).
    release_lto = os.environ.get("CARGO_PROFILE_RELEASE_LTO", "thin").lower()
    lto = ["-C", "lto=thin"] if host_build.name == "release" and release_lto not in ("off", "false") else []
    checked(["rustc", "--edition=2021", *lto, "-L", f"dependency={host_build / 'deps'}",
             "--extern", f"beamc_core={host_build / 'libbeamc_core.rlib'}",
             "--extern", f"beamc_wasm_abi={host_build / 'libbeamc_wasm_abi.rlib'}",
             ROOT / "crates/beamrt/tests/wasm/abi_header.rs", "-o", executable])
    checked([executable, output], stdout=subprocess.DEVNULL)
    return output


def run(command, timeout, **kwargs):
    return subprocess.run(command, cwd=ROOT, timeout=timeout, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)


def check_status(out, status, error_text):
    if out.returncode != status or error_text not in out.stderr:
        raise ValueError(f"exit {out.returncode}, expected {status}\n"
                         f"{out.stderr.decode(errors='replace')[-5000:]}")


def compare(actual, expected):
    if actual != expected:
        at = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                  min(len(actual), len(expected)))
        raise ValueError(f"stdout differs at byte {at} ({len(actual)} vs {len(expected)} bytes)\n"
                         f"  got: {actual[at:at + 100]!r}\n  expected: {expected[at:at + 100]!r}")


def comparable_stdout(case, stdout):
    if case.test != "e2e_hibernate_with_otp_preloaded_erlang":
        return stdout
    # Match the native fixture's idle CPU bound. Wall-clock scheduling changes
    # the reported CPU counter, while the hibernate result is deterministic.
    diagnostic, _, payload = stdout.partition(b"\n")
    match = re.fullmatch(rb"\{idle_cpu_ms,([0-9]+)\}", diagnostic)
    if match is None or int(match[1]) >= 50:
        raise ValueError(f"invalid hibernate idle CPU measurement: {diagnostic!r}")
    return payload


def run_case(case, args, root, abi, target_dir):
    out = root / case.label
    out.mkdir()
    host_build = target_dir / args.profile
    beamc = host_build / "beamc"
    targets = ("native", *WASM_TARGETS)
    results = []
    reference = {}
    env = {**os.environ, "BEAMRT_SCHEDULERS": "1"}
    if args.report_memory:
        env["BEAMC_WASM_REPORT_MEMORY"] = "1"
    for target in targets:
        exe = out / ("native" if target == "native" else f"{target}.wasm")
        runtime = runtime_archive(target_dir, target, args.profile)
        target_flags = [] if target == "native" else ["--target", target]
        builds = [("normal", exe, False, None)]
        if target != "native" and {"gc", "triple"}.intersection(case.modes):
            builds.append(("gc", exe.with_suffix(".gc.wasm"), True, None))
        for tier in ("min-budget", "cps"):
            if target != "native" and tier in case.modes:
                builds.append((tier, exe.with_suffix(f".{tier}.wasm"), False, tier))
        linked = {}
        for variant, artifact, stress_gc, tier in builds:
            link_mode = "link" if variant == "normal" else f"link-{variant}"
            try:
                extra = dict(case.link_extra).get(target)
                extra_flags = ["--link-extra", extra] if extra else []
                compile_env = {**os.environ, "BEAMC_WASM_STRESS_GC": str(int(stress_gc))}
                compile_env.pop("BEAMC_WASM_TIER", None)
                if tier is not None:
                    compile_env["BEAMC_WASM_TIER"] = tier
                result = run([beamc, *target_flags, *extra_flags, "--emit", "exe", "--entry", case.entry,
                              "--runtime", runtime, "--cache-dir", cache_dir(root), *case.flags,
                              "-o", artifact, *case.beams], args.timeout,
                             env=compile_env)
                check_status(result, 0, b"")
            except (OSError, subprocess.TimeoutExpired, ValueError) as error:
                results.append((target, link_mode, "FAIL", str(error)))
                continue
            size = artifact.stat().st_size
            results.append((target, link_mode, "PASS", f"{size / 1000:.1f} KB ({size} bytes)"))
            linked[variant] = artifact
            task = case.label.removeprefix("clbg_")
            if (target == "wasm32-unknown-unknown" and variant == "normal"
                    and task in args.size_baseline):
                baseline = args.size_baseline[task]
                delta = 100 * (size - baseline) / baseline
                status = "PASS" if size * 5 <= baseline * 6 else "FAIL"
                results.append((target, "size", status, f"{baseline} -> {size} bytes ({delta:+.2f}%)"))
        for index, invocation in enumerate(case.invocations):
            modes = ("normal",) if target == "native" else case.modes
            for mode in modes:
                name = ",".join(invocation.args)
                label = f"{mode}/{name}" if name else mode
                variant = "gc" if mode in ("gc", "triple") else mode if mode in ("min-budget", "cps") else "normal"
                if (exe := linked.get(variant)) is None:
                    continue
                try:
                    if target == "native":
                        child = run([exe, *invocation.args], args.timeout, env=env)
                    else:
                        node_flags = ["--liftoff-only", "--stack-size=96"] if mode == "liftoff" else []
                        stress = "normal" if mode in ("liftoff", "min-budget", "cps") else mode
                        child = args.hosts.run([abi, target, stress, exe, *invocation.args],
                                               args.timeout, flags=node_flags, env=env)
                    check_status(child, case.status, case.error_text)
                    stdout = comparable_stdout(case, child.stdout)
                    if target == "native":
                        if invocation.expected:
                            compare(stdout, invocation.expected.read_bytes())
                        reference[index] = stdout
                    elif index in reference:
                        compare(stdout, reference[index])
                    else:
                        raise ValueError("no passing native baseline")
                    detail = f"{len(child.stdout)} stdout bytes"
                    if args.report_memory and target != "native":
                        peak = re.search(rb"(?m)^beamc_wasm_peak_bytes=(\d+)$", child.stderr)
                        if not peak:
                            raise ValueError("host did not report peak Wasm memory")
                        detail += f", peak linear memory {int(peak.group(1))} bytes"
                    results.append((target, label, "PASS", detail))
                except (OSError, subprocess.TimeoutExpired, ValueError) as error:
                    results.append((target, label, "FAIL", str(error)))
    return case, results


def deep_fixture(root, compiler):
    module = "wasm_deep_recursion"
    source = TESTS / f"wasm_fixtures/{module}.erl"
    checked([compiler, "+deterministic", "-o", root, source])
    # The corpus covers forced collections separately. Scanning a million live
    # frames at every allocation would measure quadratic GC work instead of stack depth.
    return Case("deep", module, f"{module}:main/0", (root / f"{module}.beam", E2E / "otp29_lists.beam"),
                modes=("normal", "reds", "stack", "min-budget", "cps"))


def chunk_entry_fixtures(root, erlc):
    module = "wasm_chunk_entry"
    checked([erlc, "+deterministic", "-o", root, TESTS / f"wasm_fixtures/{module}.erl"])
    beams = (root / f"{module}.beam",)
    # Stack stress puts each frame in its own chunk, so Scheme S tail calls
    # enter direct bodies at an empty chunk's link. The stress_gc builds also
    # assert that no direct body starts there.
    return [
        Case("wasm", module, f"{module}:main/1", beams,
             invocations=(Invocation(args=("1000000",)),),
             modes=("normal", "reds", "stack", "min-budget", "cps")),
        Case("wasm", module, f"{module}:main/1", beams, name=f"{module}_gc",
             invocations=(Invocation(args=("2000",)),), modes=("gc", "triple")),
    ]


EMITTER_CASES = (
    Case("wasm", "wasm_emitter_exceptions", "wasm_emitter:main/0", (), modes=(*MODES, "liftoff")),
    Case("wasm", "wasm_emitter_arithmetic", "wasm_tagged_arith:matrix/0", ()),
    Case("wasm", "wasm_emitter_arithmetic_random", "wasm_tagged_arith:random/0", (),
         modes=("normal", "cps")),
    Case("wasm", "wasm_emitter_call_protocol", "wasm_call_protocol:main/0", (),
         modes=(*MODES, "liftoff")),
    Case("wasm", "wasm_emitter_exact_eq", "wasm_exact_eq:main/0", (),
         modes=(*MODES, "liftoff")),
)


def emitter_fixtures(scratch, erlc, cases):
    sources = TESTS / "wasm_fixtures"
    beams = {}
    for case in cases:
        module = case.entry.split(":")[0]
        if module not in beams:
            source = sources / f"{module}.erl"
            beam = scratch / f"{module}.beam"
            if module == "wasm_emitter":
                escript = Path(erlc).with_name("escript")
                checked([escript, sources / "assemble_wasm_emitter.escript", source, beam])
            else:
                checked([erlc, "+deterministic", "-o", scratch, source])
            beams[module] = beam
        yield replace(case, beams=(beams[module],))


STATIC_NIF_CASES = (
    Case("e2e_beamrt", "e2e_standalone_with_static_nif_omits_cabi_wrappers",
         "static_nif:main/0", (), name="wasm_static_nif_object"),
    Case("e2e_beamrt", "e2e_static_nif_archive_loads_from_the_bundle_without_glue",
         "static_nif:main/0", (), name="wasm_static_nif_archive"),
)


STATIC_NIF_LEAF_CASE = Case(
    "wasm", "wasm_static_nif_leaf", "leaf_override:main/0", (), modes=(*MODES, "liftoff")
)


def compile_static_nif(root, source, make_archive=False):
    include = ROOT / "crates/beamrt/include"
    clang = os.environ.get("WASM_CLANG", "clang")
    objects, archives = [], []
    if make_archive:
        llvm_ar = os.environ.get("LLVM_AR")
        if llvm_ar is None:
            llvm_ar = checked([clang, "-print-prog-name=llvm-ar"], stdout=subprocess.PIPE,
                              text=True).stdout.strip()

    for target in ("native", *WASM_TARGETS):
        obj = root / f"{source.stem}-{target}.o"
        archive = obj.with_suffix(".a")
        # These fixtures have no libc dependency. Keep Clang's target headers even
        # when a runner also has host libc headers under /usr/include.
        compile_to = [] if target == "native" else [f"--target={target}", "-nostdlibinc"]
        checked([clang, *compile_to, "-O2", "-Wall", "-Wextra", "-Werror", "-DSTATIC_ERLANG_NIF",
                 "-I", include, "-c", source, "-o", obj])
        objects.append((target, obj))
        if make_archive:
            checked(["ar" if target == "native" else llvm_ar, "rcs", archive, obj])
            archives.append((target, archive))
    return objects, archives


def static_nif_leaf_fixture(root, erlc):
    source = TESTS / "wasm_fixtures/nif_leaf"
    # OTP warns about the two bootstrap BIFs missing from this synthetic erlang module.
    checked([erlc, "-W0", "+deterministic", "-o", root, source / "erlang.erl"])
    checked([erlc, "+deterministic", "-o", root, source / "leaf_override.erl"])
    objects, _ = compile_static_nif(root, source / "override.c")
    expected = root / "leaf_override.out"
    expected.write_bytes(b"ok\n")
    return replace(STATIC_NIF_LEAF_CASE,
                   beams=(root / "erlang.beam", root / "leaf_override.beam"),
                   invocations=(Invocation(expected=expected),), link_extra=objects)


def static_nif_fixtures(root, erlc, cases):
    fixtures = TESTS / "wasm_fixtures"
    checked([erlc, "+deterministic", "-o", root, fixtures / "static_nif.erl"])
    objects, archives = compile_static_nif(
        root, fixtures / "static_nif.c", STATIC_NIF_CASES[1] in cases)
    expected = root / "static_nif.out"
    expected.write_bytes(b"{4294967338,255}\nbadarg\n")
    return [
        replace(case, beams=(root / "static_nif.beam",),
                invocations=(Invocation(expected=expected),),
                link_extra=archives if case == STATIC_NIF_CASES[1] else objects)
        for case in cases
    ]


def check_reductions(args, scratch, abi, target_dir, module="wasm_direct_tier",
                     tiers=("direct", "cps")):
    case = scratch / f"{module}.beam"
    work = scratch / f"reductions-{module}"
    work.mkdir(exist_ok=True)
    beamc = target_dir / args.profile / "beamc"
    lines = []
    for target in WASM_TARGETS:
        outputs = {"normal": [], "reds": []}
        runtime = runtime_archive(target_dir, target, args.profile)
        for tier in tiers:
            artifact = work / f"reductions-{module}-{target}-{tier}.wasm"
            env = os.environ.copy()
            env.pop("BEAMC_WASM_TIER", None)
            if tier != "direct":
                env["BEAMC_WASM_TIER"] = tier
            compiled = run([beamc, "--target", target, "--emit", "exe", "--entry",
                            f"{module}:reductions/0", "--runtime", runtime,
                            "-o", artifact, case], args.timeout, env=env)
            check_status(compiled, 0, b"")
            for mode, values in outputs.items():
                child = args.hosts.run([abi, target, mode, artifact], args.timeout)
                check_status(child, 0, b"")
                values.append(child.stdout)
        for mode, values in outputs.items():
            for value in values[1:]:
                compare(value, values[0])
            if int(values[0]) <= 0:
                raise ValueError("non-positive reductions")
            lines.append(f"PASS {module} {target} {mode} reductions parity: {int(values[0])}")
    return lines



def check_input_order(args, scratch, abi, target_dir):
    """The compiler numbers modules by name, so neither the order of the inputs nor their
    directory changes an executable. The command line still orders the on_load
    functions and names the default entry."""
    work = scratch / "input-order"
    work.mkdir(exist_ok=True)
    host_build = target_dir / args.profile
    beamc = host_build / "beamc"
    env = {**os.environ, "BEAMRT_SCHEDULERS": "1"}
    lines = []

    def build(target, out, beams, entry, cwd=ROOT):
        out.parent.mkdir(parents=True, exist_ok=True)
        runtime = runtime_archive(target_dir, target, args.profile)
        flags = [] if target == "native" else ["--target", target]
        flags += ["--entry", entry] if entry else []
        result = subprocess.run([beamc, *flags, "--emit", "exe", "--runtime",
                                 runtime, "-o", out, *beams], cwd=cwd,
                                timeout=args.timeout, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        check_status(result, 0, b"")

    def execute(target, exe):
        child = (run([exe], args.timeout, env=env) if target == "native" else
                 args.hosts.run([abi, target, "normal", exe], args.timeout, env=env))
        check_status(child, 0, b"")
        return child.stdout

    # The same program from its own directory in command-line order, from a copy in
    # reverse order, and from a copy among unrelated files in another order with the
    # copy as the working directory. The executables have the same name: a native
    # executable's UUID depends on it.
    modules = ["pidigits", "lists", "io_lib", "io_lib_format", "io_real"]
    sources = [CLBG / "pidigits.beam", *(CLBG / f"otp29/{m}.beam" for m in modules[1:])]
    plain, mixed = work / "order-plain", work / "order-mixed"
    for directory in (plain, mixed):
        directory.mkdir()
        for source in sources:
            shutil.copy(source, directory)
    shutil.copy(CLBG / "nbody.beam", mixed)
    (mixed / "unrelated.app").write_text("{application,unrelated,[{modules,[nbody]}]}.\n")
    layouts = [(ROOT, sources),
               (ROOT, [plain / f"{m}.beam" for m in reversed(modules)]),
               (mixed, [f"{m}.beam" for m in ("io_lib", "pidigits", "io_real", "lists",
                                               "io_lib_format")])]
    for target in ("native", *WASM_TARGETS):
        name = "prog" if target == "native" else "prog.wasm"
        products = []
        for index, (cwd, beams) in enumerate(layouts):
            out = work / f"order-{target}-{index}" / name
            build(target, out, beams, "pidigits:main/1", cwd)
            products.append(out.read_bytes())
        if any(product != products[0] for product in products[1:]):
            raise ValueError(f"{target}: the executable depends on the order or directory "
                             "of the inputs")
        lines.append(f"PASS wasm_input_order {target}: {len(layouts)} layouts, "
                     f"{len(products[0])} identical bytes")

    fixtures = work / "order-fixtures"
    fixtures.mkdir()
    for module in ("main", "a", "b", "x", "y"):
        checked([args.erlc, "+deterministic", "-o", fixtures,
                 TESTS / f"wasm_fixtures/wasm_order_{module}.erl"])

    def beam(module):
        return fixtures / f"wasm_order_{module}.beam"

    expectations = [
        ("on_load a, b", "wasm_order_main:main/0", ["main", "a", "b"],
         b"on_load_a\non_load_b\nmain\n"),
        ("on_load b, a", "wasm_order_main:main/0", ["main", "b", "a"],
         b"on_load_b\non_load_a\nmain\n"),
        ("default entry x", None, ["x", "y"], b"main_x\n"),
        ("default entry y", None, ["y", "x"], b"main_y\n"),
    ]
    for target in ("native", *WASM_TARGETS):
        for index, (label, entry, modules, expected) in enumerate(expectations):
            out = work / f"order-semantics-{target}-{index}" / (
                "prog" if target == "native" else "prog.wasm")
            build(target, out, [beam(m) for m in modules], entry)
            compare(execute(target, out), expected)
            lines.append(f"PASS wasm_input_order {target} {label}")
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("release", "debug"), default="release")
    parser.add_argument("--no-build", action="store_true", help="reuse compiler and three runtime archives")
    parser.add_argument("--report-memory", action="store_true", help="also report peak Wasm linear memory")
    parser.add_argument("--list", action="store_true", help="check inventory without compiling")
    parser.add_argument("--size-baseline", type=Path, help="check the seven CLBG reactor sizes against a workerd results JSON")
    parser.add_argument("--case", action="append", default=[], help="select tests by shell glob (repeatable)")
    parser.add_argument("--jobs", type=int, default=1, help="number of simultaneous fixture processes")
    parser.add_argument("--timeout", type=int, default=300, help="timeout per build or execution in seconds")
    otp = os.environ.get("BEAMC_OTP29")
    parser.add_argument("--erlc", default=Path(otp) / "bin/erlc" if otp else "erlc")
    args = parser.parse_args()

    if args.size_baseline:
        baseline = json.loads(args.size_baseline.read_text())
        args.size_baseline = {row["task"]: row["wasm_bin_bytes"] for row in baseline["tasks"]
                              if row["task"] in CLBG_SIZE_TASKS}
        if args.size_baseline.keys() != set(CLBG_SIZE_TASKS) or min(args.size_baseline.values()) <= 0:
            parser.error("--size-baseline must include all seven CLBG workloads")
    else:
        args.size_baseline = {}

    cases = E2E_CASES + FLOAT_CASES + CLBG_CASES
    inventory(cases + list(STATIC_NIF_CASES))

    def selected(*names):
        return not args.case or any(fnmatchcase(name, glob) for glob in args.case for name in names)

    if args.list:
        for case in cases + [*STATIC_NIF_CASES, STATIC_NIF_LEAF_CASE, *EMITTER_CASES]:
            if selected(case.label, case.test, *case.equivalent_tests):
                tests = ", ".join(case.equivalent_tests)
                alias = f" (also {tests})" if tests else ""
                print(f"  COMPARE {case.suite}/{case.label}{alias}")
        if selected("wasm_fast_ops"):
            print("  COMPARE wasm/wasm_fast_ops")
        if selected("wasm_deep_recursion"):
            print("  COMPARE deep/wasm_deep_recursion")
        if selected("wasm_direct_tier"):
            print("  COMPARE wasm/wasm_direct_tier")
        if selected("wasm_chunk_entry"):
            print("  COMPARE wasm/wasm_chunk_entry")
        if selected("wasm_base_clause"):
            print("  COMPARE wasm/wasm_base_clause")
        if selected("wasm_input_order"):
            print("  COMPARE wasm/wasm_input_order")
        return 0
    cases = [case for case in cases if selected(case.label, case.test, *case.equivalent_tests)]
    deep = selected("wasm_deep_recursion")
    fast_ops = selected("wasm_fast_ops")
    direct_tier = selected("wasm_direct_tier")
    chunk_entry = selected("wasm_chunk_entry")
    base_clause = selected("wasm_base_clause")
    input_order = selected("wasm_input_order")
    static_nifs = [case for case in STATIC_NIF_CASES if selected(case.label, case.test)]
    emitter_cases = [case for case in EMITTER_CASES if selected(case.label)]
    static_nif_leaf = selected(STATIC_NIF_LEAF_CASE.label)
    if args.size_baseline and not {f"clbg_{task}" for task in CLBG_SIZE_TASKS}.issubset(
            case.label for case in cases):
        parser.error("--size-baseline requires selecting all seven CLBG workloads")
    if not any((cases, deep, static_nifs, static_nif_leaf, fast_ops, direct_tier, chunk_entry,
                base_clause, emitter_cases, input_order)):
        parser.error("no fixtures matched --case")
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    if not args.no_build:
        build(args.profile)
    totals = Counter()
    with TemporaryDirectory(prefix="beamc-wasm-corpus-") as temp:
        scratch = Path(temp)
        for index, case in enumerate(cases):
            if not any(path.suffix == ".erl" for path in case.beams):
                continue
            compiled = scratch / f"fixture-{index}"
            compiled.mkdir()
            beams = []
            for path in case.beams:
                if path.suffix == ".erl":
                    checked([args.erlc, "+deterministic", "-o", compiled, path])
                    path = compiled / path.with_suffix(".beam").name
                beams.append(path)
            cases[index] = replace(case, beams=tuple(beams))
        abi = generate_abi(scratch, target_dir / args.profile)
        if deep:
            cases.append(deep_fixture(scratch, args.erlc))
        if fast_ops:
            source = TESTS / "wasm_fixtures/wasm_fast_ops.erl"
            checked([args.erlc, "+deterministic", "-o", scratch, source])
            cases.append(Case("wasm", "wasm_fast_ops", "wasm_fast_ops:main/0",
                              (scratch / "wasm_fast_ops.beam", E2E / "otp29_lists.beam"),
                              flags=("--tree-shake",)))
        extra_checks = []
        if direct_tier:
            source = TESTS / "wasm_fixtures/wasm_direct_tier.erl"
            checked([args.erlc, "+deterministic", "-o", scratch, source])
            cases.append(Case("wasm", "wasm_direct_tier", "wasm_direct_tier:main/0",
                              (scratch / "wasm_direct_tier.beam",), modes=(*MODES, "liftoff")))
            extra_checks.append(("reductions", "wasm_direct_tier reductions parity",
                                 check_reductions, (args, scratch, abi, target_dir)))
        if chunk_entry:
            cases.extend(chunk_entry_fixtures(scratch, args.erlc))
        if base_clause:
            source = TESTS / "wasm_fixtures/wasm_base_clause.erl"
            checked([args.erlc, "+deterministic", "-o", scratch, source])
            cases.append(Case("wasm", "wasm_base_clause", "wasm_base_clause:main/0",
                              (scratch / "wasm_base_clause.beam",),
                              modes=(*MODES, "liftoff")))
            # Inlined base clauses charge what their calls charged. The
            # min-budget tier makes every call instead.
            extra_checks.append(("reductions", "wasm_base_clause reductions parity",
                                 check_reductions,
                                 (args, scratch, abi, target_dir, "wasm_base_clause",
                                  ("direct", "cps", "min-budget"))))
        if input_order:
            extra_checks.append(("input-order", "wasm_input_order",
                                 check_input_order, (args, scratch, abi, target_dir)))
        if static_nifs:
            cases.extend(static_nif_fixtures(scratch, args.erlc, static_nifs))
        if static_nif_leaf:
            cases.append(static_nif_leaf_fixture(scratch, args.erlc))
        cases.extend(emitter_fixtures(scratch, args.erlc, emitter_cases))
        if any(case.label == "wasm_emitter_call_protocol" for case in emitter_cases):
            # Forwarder calls that enter their workers charge the same reductions.
            extra_checks.append(("reductions", "wasm_call_protocol reductions parity",
                                 check_reductions,
                                 (args, scratch, abi, target_dir, "wasm_call_protocol")))
        for case in cases:
            for beam in case.beams:
                if not beam.is_file():
                    parser.error(f"{case.label}: missing BEAM {beam}")

        def run_extra(category, fail_prefix, fn, fn_args):
            try:
                return category, fail_prefix, fn(*fn_args), None
            except (OSError, subprocess.TimeoutExpired, ValueError) as error:
                return category, fail_prefix, [], error

        with CorpusPool(HOST) as args.hosts, ThreadPoolExecutor(max_workers=args.jobs) as pool:
            extra_futures = [pool.submit(run_extra, *item) for item in extra_checks]
            case_futures = [pool.submit(run_case, case, args, scratch, abi, target_dir) for case in cases]
            for future in extra_futures:
                category, fail_prefix, lines, error = future.result()
                for line in lines:
                    print(line, flush=True)
                if error is not None:
                    totals["wasm", category, "FAIL"] += 1
                    print(f"FAIL {fail_prefix}: {error}", flush=True)
            for future in case_futures:
                case, rows = future.result()
                for target, mode, status, detail in rows:
                    totals[target, mode.split("/", 1)[0], status] += 1
                    print(f"{status} {case.label} {target} {mode}: {detail}", flush=True)
    print(f"Summary for {len(cases)} linked fixture configurations")
    for (target, mode, status), count in sorted(totals.items()):
        print(f"  {target:25} {mode:6} {status} {count}")
    return int(any(status == "FAIL" for _, _, status in totals))


if __name__ == "__main__":
    sys.exit(main())
