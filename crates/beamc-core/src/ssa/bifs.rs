//! OTP 29 BIF table: every `{M, F, A}` for which `erlang:is_builtin(M, F, A)` is true in an
//! OTP 29.1.2 emulator (all exported functions of every module on the code path + preloaded).
//!
//! Sorted bytewise by `(module, function)` then arity for binary search. A remote call to one
//! of these MFAs is lifted to `SsaInstr::CallBif` (implemented by `beamrt`), even when the
//! module is part of the closed world (its Erlang definition is only a stub).

use super::atoms::cmp_bytes;

#[derive(Clone, Copy)]
pub struct BifEntry {
    pub module: &'static str,
    pub function: &'static str,
    pub arity: u8,
}

const BIF_COUNT: usize = 559;

macro_rules! bif_entries {
    ($(($module:literal, $function:literal, $arity:literal)),+ $(,)?) => {
        pub const BIFS: &[(&str, &str, u8)] = &[$(($module, $function, $arity)),+];

        const BIF_ROWS: [BifEntry; BIF_COUNT] = [
            $(BifEntry { module: $module, function: $function, arity: $arity }),+
        ];
    };
}

bif_entries! {
    ("atomics", "add", 3),
    ("atomics", "add_get", 3),
    ("atomics", "compare_exchange", 4),
    ("atomics", "exchange", 3),
    ("atomics", "get", 2),
    ("atomics", "info", 1),
    ("atomics", "put", 3),
    ("binary", "at", 2),
    ("binary", "compile_pattern", 1),
    ("binary", "copy", 1),
    ("binary", "copy", 2),
    ("binary", "decode_unsigned", 1),
    ("binary", "decode_unsigned", 2),
    ("binary", "encode_unsigned", 1),
    ("binary", "encode_unsigned", 2),
    ("binary", "first", 1),
    ("binary", "last", 1),
    ("binary", "list_to_bin", 1),
    ("binary", "longest_common_prefix", 1),
    ("binary", "longest_common_suffix", 1),
    ("binary", "match", 2),
    ("binary", "match", 3),
    ("binary", "matches", 2),
    ("binary", "matches", 3),
    ("binary", "part", 2),
    ("binary", "part", 3),
    ("binary", "referenced_byte_size", 1),
    ("binary", "split", 2),
    ("binary", "split", 3),
    ("code", "coverage_support", 0),
    ("code", "get_coverage", 2),
    ("code", "get_coverage_mode", 0),
    ("code", "get_coverage_mode", 1),
    ("code", "get_debug_info", 1),
    ("code", "reset_coverage", 1),
    ("code", "set_coverage_mode", 1),
    ("erl_ddll", "demonitor", 1),
    ("erl_ddll", "format_error_int", 1),
    ("erl_ddll", "info", 2),
    ("erl_ddll", "loaded_drivers", 0),
    ("erl_ddll", "monitor", 2),
    ("erl_ddll", "try_load", 3),
    ("erl_ddll", "try_unload", 2),
    ("erl_debugger", "breakpoint", 3),
    ("erl_debugger", "breakpoints", 1),
    ("erl_debugger", "breakpoints", 3),
    ("erl_debugger", "instrumentations", 0),
    ("erl_debugger", "peek_stack_frame_slot", 4),
    ("erl_debugger", "peek_xreg", 3),
    ("erl_debugger", "register", 1),
    ("erl_debugger", "stack_frames", 2),
    ("erl_debugger", "supported", 0),
    ("erl_debugger", "toggle_instrumentations", 1),
    ("erl_debugger", "unregister", 2),
    ("erl_debugger", "whereis", 0),
    ("erl_debugger", "xregs_count", 1),
    ("erlang", "!", 2),
    ("erlang", "*", 2),
    ("erlang", "+", 1),
    ("erlang", "+", 2),
    ("erlang", "++", 2),
    ("erlang", "-", 1),
    ("erlang", "-", 2),
    ("erlang", "--", 2),
    ("erlang", "/", 2),
    ("erlang", "/=", 2),
    ("erlang", "<", 2),
    ("erlang", "=/=", 2),
    ("erlang", "=:=", 2),
    ("erlang", "=<", 2),
    ("erlang", "==", 2),
    ("erlang", ">", 2),
    ("erlang", ">=", 2),
    ("erlang", "abs", 1),
    ("erlang", "adler32", 1),
    ("erlang", "adler32", 2),
    ("erlang", "adler32_combine", 3),
    ("erlang", "alias", 1),
    ("erlang", "and", 2),
    ("erlang", "append", 2),
    ("erlang", "append_element", 2),
    ("erlang", "apply", 2),
    ("erlang", "apply", 3),
    ("erlang", "atom_to_binary", 2),
    ("erlang", "atom_to_list", 1),
    ("erlang", "band", 2),
    ("erlang", "binary_part", 2),
    ("erlang", "binary_part", 3),
    ("erlang", "binary_to_atom", 2),
    ("erlang", "binary_to_existing_atom", 2),
    ("erlang", "binary_to_float", 1),
    ("erlang", "binary_to_list", 1),
    ("erlang", "binary_to_list", 3),
    ("erlang", "binary_to_term", 1),
    ("erlang", "binary_to_term", 2),
    ("erlang", "bit_size", 1),
    ("erlang", "bitstring_to_list", 1),
    ("erlang", "bnot", 1),
    ("erlang", "bor", 2),
    ("erlang", "bsl", 2),
    ("erlang", "bsr", 2),
    ("erlang", "bump_reductions", 1),
    ("erlang", "bxor", 2),
    ("erlang", "byte_size", 1),
    ("erlang", "call_on_load_function", 1),
    ("erlang", "cancel_timer", 1),
    ("erlang", "cancel_timer", 2),
    ("erlang", "ceil", 1),
    ("erlang", "check_old_code", 1),
    ("erlang", "crc32", 1),
    ("erlang", "crc32", 2),
    ("erlang", "crc32_combine", 3),
    ("erlang", "date", 0),
    ("erlang", "decode_packet", 3),
    ("erlang", "delete_element", 2),
    ("erlang", "delete_module", 1),
    ("erlang", "demonitor", 1),
    ("erlang", "demonitor", 2),
    ("erlang", "display", 1),
    ("erlang", "display_string", 2),
    ("erlang", "dist_ctrl_get_data", 1),
    ("erlang", "dist_ctrl_get_data_notification", 1),
    ("erlang", "dist_ctrl_get_opt", 2),
    ("erlang", "dist_ctrl_input_handler", 2),
    ("erlang", "dist_ctrl_put_data", 2),
    ("erlang", "dist_ctrl_set_opt", 3),
    ("erlang", "dist_get_stat", 1),
    ("erlang", "div", 2),
    ("erlang", "dt_append_vm_tag_data", 1),
    ("erlang", "dt_get_tag", 0),
    ("erlang", "dt_get_tag_data", 0),
    ("erlang", "dt_prepend_vm_tag_data", 1),
    ("erlang", "dt_put_tag", 1),
    ("erlang", "dt_restore_tag", 1),
    ("erlang", "dt_spread_tag", 1),
    ("erlang", "element", 2),
    ("erlang", "erase", 0),
    ("erlang", "erase", 1),
    ("erlang", "error", 1),
    ("erlang", "error", 2),
    ("erlang", "error", 3),
    ("erlang", "exit", 1),
    ("erlang", "exit", 2),
    ("erlang", "exit", 3),
    ("erlang", "exit_signal", 2),
    ("erlang", "exit_signal", 3),
    ("erlang", "external_size", 1),
    ("erlang", "external_size", 2),
    ("erlang", "finish_after_on_load", 2),
    ("erlang", "finish_loading", 1),
    ("erlang", "float", 1),
    ("erlang", "float_to_binary", 1),
    ("erlang", "float_to_binary", 2),
    ("erlang", "float_to_list", 1),
    ("erlang", "float_to_list", 2),
    ("erlang", "floor", 1),
    ("erlang", "fun_info", 2),
    ("erlang", "fun_info_mfa", 1),
    ("erlang", "fun_to_list", 1),
    ("erlang", "function_exported", 3),
    ("erlang", "get", 0),
    ("erlang", "get", 1),
    ("erlang", "get_keys", 0),
    ("erlang", "get_keys", 1),
    ("erlang", "get_module_info", 1),
    ("erlang", "get_module_info", 2),
    ("erlang", "group_leader", 0),
    ("erlang", "halt", 2),
    ("erlang", "has_prepared_code_on_load", 1),
    ("erlang", "hd", 1),
    ("erlang", "hibernate", 3),
    ("erlang", "insert_element", 3),
    ("erlang", "integer_to_binary", 1),
    ("erlang", "integer_to_binary", 2),
    ("erlang", "integer_to_list", 1),
    ("erlang", "integer_to_list", 2),
    ("erlang", "iolist_size", 1),
    ("erlang", "iolist_to_binary", 1),
    ("erlang", "iolist_to_iovec", 1),
    ("erlang", "is_atom", 1),
    ("erlang", "is_binary", 1),
    ("erlang", "is_bitstring", 1),
    ("erlang", "is_boolean", 1),
    ("erlang", "is_builtin", 3),
    ("erlang", "is_float", 1),
    ("erlang", "is_function", 1),
    ("erlang", "is_function", 2),
    ("erlang", "is_integer", 1),
    ("erlang", "is_integer", 3),
    ("erlang", "is_list", 1),
    ("erlang", "is_map", 1),
    ("erlang", "is_map_key", 2),
    ("erlang", "is_number", 1),
    ("erlang", "is_pid", 1),
    ("erlang", "is_port", 1),
    ("erlang", "is_process_alive", 1),
    ("erlang", "is_record", 1),
    ("erlang", "is_record", 2),
    ("erlang", "is_record", 3),
    ("erlang", "is_reference", 1),
    ("erlang", "is_tuple", 1),
    ("erlang", "length", 1),
    ("erlang", "link", 1),
    ("erlang", "link", 2),
    ("erlang", "list_to_atom", 1),
    ("erlang", "list_to_binary", 1),
    ("erlang", "list_to_bitstring", 1),
    ("erlang", "list_to_existing_atom", 1),
    ("erlang", "list_to_float", 1),
    ("erlang", "list_to_pid", 1),
    ("erlang", "list_to_port", 1),
    ("erlang", "list_to_ref", 1),
    ("erlang", "list_to_tuple", 1),
    ("erlang", "load_nif", 2),
    ("erlang", "loaded", 0),
    ("erlang", "localtime", 0),
    ("erlang", "localtime_to_universaltime", 2),
    ("erlang", "make_fun", 3),
    ("erlang", "make_ref", 0),
    ("erlang", "make_tuple", 2),
    ("erlang", "make_tuple", 3),
    ("erlang", "map_get", 2),
    ("erlang", "map_size", 1),
    ("erlang", "match_spec_test", 3),
    ("erlang", "max", 2),
    ("erlang", "md5", 1),
    ("erlang", "md5_final", 1),
    ("erlang", "md5_init", 0),
    ("erlang", "md5_update", 2),
    ("erlang", "min", 2),
    ("erlang", "module_loaded", 1),
    ("erlang", "monitor", 2),
    ("erlang", "monitor", 3),
    ("erlang", "monitor_node", 2),
    ("erlang", "monitor_node", 3),
    ("erlang", "monotonic_time", 0),
    ("erlang", "monotonic_time", 1),
    ("erlang", "nif_error", 1),
    ("erlang", "nif_error", 2),
    ("erlang", "node", 0),
    ("erlang", "node", 1),
    ("erlang", "nodes", 0),
    ("erlang", "nodes", 1),
    ("erlang", "nodes", 2),
    ("erlang", "not", 1),
    ("erlang", "now", 0),
    ("erlang", "or", 2),
    ("erlang", "phash", 2),
    ("erlang", "phash2", 1),
    ("erlang", "phash2", 2),
    ("erlang", "pid_to_list", 1),
    ("erlang", "port_get_data", 1),
    ("erlang", "port_set_data", 2),
    ("erlang", "port_to_list", 1),
    ("erlang", "ports", 0),
    ("erlang", "posixtime_to_universaltime", 1),
    ("erlang", "pre_loaded", 0),
    ("erlang", "process_flag", 2),
    ("erlang", "process_info", 1),
    ("erlang", "process_info", 2),
    ("erlang", "processes", 0),
    ("erlang", "put", 2),
    ("erlang", "raise", 3),
    ("erlang", "read_timer", 1),
    ("erlang", "read_timer", 2),
    ("erlang", "ref_to_list", 1),
    ("erlang", "register", 2),
    ("erlang", "registered", 0),
    ("erlang", "rem", 2),
    ("erlang", "resume_process", 1),
    ("erlang", "round", 1),
    ("erlang", "self", 0),
    ("erlang", "send", 2),
    ("erlang", "send", 3),
    ("erlang", "send_after", 3),
    ("erlang", "send_after", 4),
    ("erlang", "seq_trace", 2),
    ("erlang", "seq_trace_info", 1),
    ("erlang", "seq_trace_print", 1),
    ("erlang", "seq_trace_print", 2),
    ("erlang", "setelement", 3),
    ("erlang", "setnode", 2),
    ("erlang", "size", 1),
    ("erlang", "spawn", 3),
    ("erlang", "spawn_link", 3),
    ("erlang", "spawn_opt", 4),
    ("erlang", "spawn_request_abandon", 1),
    ("erlang", "split_binary", 2),
    ("erlang", "start_timer", 3),
    ("erlang", "start_timer", 4),
    ("erlang", "statistics", 1),
    ("erlang", "subtract", 2),
    ("erlang", "system_flag", 2),
    ("erlang", "system_info", 1),
    ("erlang", "system_monitor", 0),
    ("erlang", "system_monitor", 1),
    ("erlang", "system_monitor", 2),
    ("erlang", "system_profile", 0),
    ("erlang", "system_profile", 2),
    ("erlang", "system_time", 0),
    ("erlang", "system_time", 1),
    ("erlang", "term_to_binary", 1),
    ("erlang", "term_to_binary", 2),
    ("erlang", "term_to_iovec", 1),
    ("erlang", "term_to_iovec", 2),
    ("erlang", "throw", 1),
    ("erlang", "time", 0),
    ("erlang", "time_offset", 0),
    ("erlang", "time_offset", 1),
    ("erlang", "timestamp", 0),
    ("erlang", "tl", 1),
    ("erlang", "trace_delivered", 1),
    ("erlang", "trace_info", 2),
    ("erlang", "trunc", 1),
    ("erlang", "tuple_size", 1),
    ("erlang", "tuple_to_list", 1),
    ("erlang", "unalias", 1),
    ("erlang", "unique_integer", 0),
    ("erlang", "unique_integer", 1),
    ("erlang", "universaltime", 0),
    ("erlang", "universaltime_to_localtime", 1),
    ("erlang", "universaltime_to_posixtime", 1),
    ("erlang", "unlink", 1),
    ("erlang", "unregister", 1),
    ("erlang", "whereis", 1),
    ("erlang", "xor", 2),
    ("erlang", "yield", 0),
    ("error_logger", "warning_map", 0),
    ("erts_debug", "breakpoint", 2),
    ("erts_debug", "copy_shared", 2),
    ("erts_debug", "dirty", 3),
    ("erts_debug", "dirty_cpu", 2),
    ("erts_debug", "dirty_io", 2),
    ("erts_debug", "disassemble", 1),
    ("erts_debug", "dist_ext_to_term", 2),
    ("erts_debug", "flat_size", 1),
    ("erts_debug", "get_internal_state", 1),
    ("erts_debug", "instructions", 0),
    ("erts_debug", "interpreter_size", 0),
    ("erts_debug", "lcnt_clear", 0),
    ("erts_debug", "lcnt_collect", 0),
    ("erts_debug", "lcnt_control", 1),
    ("erts_debug", "lcnt_control", 2),
    ("erts_debug", "map_info", 1),
    ("erts_debug", "same", 2),
    ("erts_debug", "set_internal_state", 2),
    ("erts_debug", "size_shared", 1),
    ("erts_debug", "unaligned_bitstring", 2),
    ("erts_internal", "abort_pending_connection", 2),
    ("erts_internal", "atomics_new", 2),
    ("erts_internal", "beamfile_chunk", 2),
    ("erts_internal", "beamfile_module_md5", 1),
    ("erts_internal", "binary_to_integer", 2),
    ("erts_internal", "check_dirty_process_code", 2),
    ("erts_internal", "check_process_code", 1),
    ("erts_internal", "cmp_term", 2),
    ("erts_internal", "counters_add", 3),
    ("erts_internal", "counters_get", 2),
    ("erts_internal", "counters_info", 1),
    ("erts_internal", "counters_new", 1),
    ("erts_internal", "counters_put", 3),
    ("erts_internal", "create_dist_channel", 3),
    ("erts_internal", "dirty_process_handle_signals", 1),
    ("erts_internal", "dist_spawn_request", 4),
    ("erts_internal", "erase_persistent_terms", 0),
    ("erts_internal", "ets_lookup_binary_info", 2),
    ("erts_internal", "ets_raw_first", 1),
    ("erts_internal", "ets_raw_next", 2),
    ("erts_internal", "ets_super_user", 1),
    ("erts_internal", "garbage_collect", 1),
    ("erts_internal", "gather_alloc_histograms", 1),
    ("erts_internal", "gather_carrier_info", 1),
    ("erts_internal", "get_creation", 0),
    ("erts_internal", "get_dflags", 0),
    ("erts_internal", "group_leader", 2),
    ("erts_internal", "group_leader", 3),
    ("erts_internal", "is_process_alive", 2),
    ("erts_internal", "is_process_executing_dirty", 1),
    ("erts_internal", "is_system_process", 1),
    ("erts_internal", "list_to_integer", 2),
    ("erts_internal", "map_hashmap_children", 1),
    ("erts_internal", "map_next", 3),
    ("erts_internal", "map_to_tuple_keys", 1),
    ("erts_internal", "new_connection", 1),
    ("erts_internal", "no_aux_work_threads", 0),
    ("erts_internal", "notify_breakpoint_hit", 3),
    ("erts_internal", "open_port", 2),
    ("erts_internal", "perf_counter_unit", 0),
    ("erts_internal", "port_call", 3),
    ("erts_internal", "port_close", 1),
    ("erts_internal", "port_command", 3),
    ("erts_internal", "port_connect", 2),
    ("erts_internal", "port_control", 3),
    ("erts_internal", "port_info", 1),
    ("erts_internal", "port_info", 2),
    ("erts_internal", "prepare_loading", 2),
    ("erts_internal", "process_display", 2),
    ("erts_internal", "process_flag", 3),
    ("erts_internal", "processes_next", 1),
    ("erts_internal", "purge_module", 2),
    ("erts_internal", "request_system_task", 3),
    ("erts_internal", "request_system_task", 4),
    ("erts_internal", "scheduler_wall_time", 1),
    ("erts_internal", "spawn_request", 4),
    ("erts_internal", "spawn_system_process", 3),
    ("erts_internal", "suspend_process", 2),
    ("erts_internal", "system_check", 1),
    ("erts_internal", "system_monitor", 1),
    ("erts_internal", "system_monitor", 3),
    ("erts_internal", "term_to_string", 2),
    ("erts_internal", "term_type", 1),
    ("erts_internal", "time_unit", 0),
    ("erts_internal", "trace", 3),
    ("erts_internal", "trace", 4),
    ("erts_internal", "trace_info", 3),
    ("erts_internal", "trace_pattern", 3),
    ("erts_internal", "trace_pattern", 4),
    ("erts_internal", "trace_session_create", 3),
    ("erts_internal", "trace_session_destroy", 1),
    ("erts_literal_area_collector", "release_area_switch", 0),
    ("erts_literal_area_collector", "send_copy_request", 3),
    ("erts_trace_cleaner", "check", 0),
    ("erts_trace_cleaner", "send_trace_clean_signal", 1),
    ("ets", "delete", 1),
    ("ets", "delete", 2),
    ("ets", "delete_object", 2),
    ("ets", "first", 1),
    ("ets", "first_lookup", 1),
    ("ets", "give_away", 3),
    ("ets", "info", 1),
    ("ets", "info", 2),
    ("ets", "insert", 2),
    ("ets", "insert_new", 2),
    ("ets", "internal_delete_all", 2),
    ("ets", "internal_request_all", 0),
    ("ets", "internal_select_delete", 2),
    ("ets", "is_compiled_ms", 1),
    ("ets", "last", 1),
    ("ets", "last_lookup", 1),
    ("ets", "lookup", 2),
    ("ets", "lookup_element", 3),
    ("ets", "lookup_element", 4),
    ("ets", "match", 1),
    ("ets", "match", 2),
    ("ets", "match", 3),
    ("ets", "match_object", 1),
    ("ets", "match_object", 2),
    ("ets", "match_object", 3),
    ("ets", "match_spec_compile", 1),
    ("ets", "match_spec_run_r", 3),
    ("ets", "member", 2),
    ("ets", "new", 2),
    ("ets", "next", 2),
    ("ets", "next_lookup", 2),
    ("ets", "prev", 2),
    ("ets", "prev_lookup", 2),
    ("ets", "rename", 2),
    ("ets", "safe_fixtable", 2),
    ("ets", "select", 1),
    ("ets", "select", 2),
    ("ets", "select", 3),
    ("ets", "select_count", 2),
    ("ets", "select_replace", 2),
    ("ets", "select_reverse", 1),
    ("ets", "select_reverse", 2),
    ("ets", "select_reverse", 3),
    ("ets", "setopts", 2),
    ("ets", "slot", 2),
    ("ets", "take", 2),
    ("ets", "update_counter", 3),
    ("ets", "update_counter", 4),
    ("ets", "update_element", 3),
    ("ets", "update_element", 4),
    ("ets", "whereis", 1),
    ("file", "native_name_encoding", 0),
    ("io", "printable_range", 0),
    ("lists", "keyfind", 3),
    ("lists", "keymember", 3),
    ("lists", "keysearch", 3),
    ("lists", "member", 2),
    ("lists", "reverse", 2),
    ("maps", "find", 2),
    ("maps", "from_keys", 2),
    ("maps", "from_list", 1),
    ("maps", "get", 2),
    ("maps", "is_key", 2),
    ("maps", "keys", 1),
    ("maps", "merge", 2),
    ("maps", "put", 3),
    ("maps", "remove", 2),
    ("maps", "take", 2),
    ("maps", "update", 3),
    ("maps", "values", 1),
    ("math", "acos", 1),
    ("math", "acosh", 1),
    ("math", "asin", 1),
    ("math", "asinh", 1),
    ("math", "atan", 1),
    ("math", "atan2", 2),
    ("math", "atanh", 1),
    ("math", "ceil", 1),
    ("math", "cos", 1),
    ("math", "cosh", 1),
    ("math", "erf", 1),
    ("math", "erfc", 1),
    ("math", "exp", 1),
    ("math", "floor", 1),
    ("math", "fmod", 2),
    ("math", "log", 1),
    ("math", "log10", 1),
    ("math", "log2", 1),
    ("math", "pow", 2),
    ("math", "sin", 1),
    ("math", "sinh", 1),
    ("math", "sqrt", 1),
    ("math", "tan", 1),
    ("math", "tanh", 1),
    ("net_kernel", "dflag_unicode_io", 1),
    ("os", "env", 0),
    ("os", "getenv", 1),
    ("os", "getpid", 0),
    ("os", "perf_counter", 0),
    ("os", "putenv", 2),
    ("os", "set_signal", 2),
    ("os", "system_time", 0),
    ("os", "system_time", 1),
    ("os", "timestamp", 0),
    ("os", "unsetenv", 1),
    ("persistent_term", "erase", 1),
    ("persistent_term", "get", 0),
    ("persistent_term", "get", 1),
    ("persistent_term", "get", 2),
    ("persistent_term", "info", 0),
    ("persistent_term", "put", 2),
    ("persistent_term", "put_new", 2),
    ("prim_file", "internal_name2native", 1),
    ("prim_file", "internal_native2name", 1),
    ("prim_file", "internal_normalize_utf8", 1),
    ("prim_file", "is_translatable", 1),
    ("re", "compile", 1),
    ("re", "compile", 2),
    ("re", "import", 1),
    ("re", "inspect", 2),
    ("re", "internal_run", 4),
    ("re", "run", 2),
    ("re", "run", 3),
    ("re", "version", 0),
    ("records", "create", 4),
    ("records", "get", 2),
    ("records", "get_definition", 2),
    ("records", "get_field_names", 1),
    ("records", "get_module", 1),
    ("records", "get_name", 1),
    ("records", "is_exported", 1),
    ("records", "update", 4),
    ("string", "list_to_float", 1),
    ("unicode", "bin_is_7bit", 1),
    ("unicode", "characters_to_binary", 2),
    ("unicode", "characters_to_list", 2),
}

/// Whether OTP registers the MFA as a built-in function.
pub fn is_otp_bif(m: &str, f: &str, a: u32) -> bool {
    let mut lo = 0;
    let mut hi = BIF_COUNT;
    loop {
        if lo >= hi {
            break false;
        }
        let mid = lo + (hi - lo) / 2;
        let c = compare_bif(mid, m, f, a);
        if c < 0 {
            lo = mid + 1;
        } else if c > 0 {
            hi = mid;
        } else {
            break true;
        }
    }
}

/// Direct-BIF fast-path overrides for OTP library wrappers (`erlang.beam`, `maps.beam`,
/// `binary.beam`) that have exact, directly-registered implementations in
/// `abi_names::direct_bif` (and inline machine code in `mach::inline_bif` for `maps:get/3`
/// and `maps:size/1`). Kept sorted bytewise by `(module, function, arity)` for binary search.
/// Note: `lists:reverse/1` is intentionally excluded because OTP raises `function_clause`
/// on non-lists/improper lists whereas `b_reverse1` delegates to `b_reverse2` (`badarg`).
const DIRECT_FAST_BIF_COUNT: usize = 14;

pub const DIRECT_FAST_BIFS: [BifEntry; DIRECT_FAST_BIF_COUNT] = [
    BifEntry { module: "binary", function: "bin_to_list", arity: 1 },
    BifEntry { module: "binary", function: "bin_to_list", arity: 2 },
    BifEntry { module: "binary", function: "bin_to_list", arity: 3 },
    BifEntry { module: "erlang", function: "atom_to_binary", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_atom", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_existing_atom", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_integer", arity: 1 },
    BifEntry { module: "erlang", function: "binary_to_integer", arity: 2 },
    BifEntry { module: "erlang", function: "list_to_integer", arity: 1 },
    BifEntry { module: "erlang", function: "list_to_integer", arity: 2 },
    BifEntry { module: "maps", function: "get", arity: 3 },
    BifEntry { module: "maps", function: "new", arity: 0 },
    BifEntry { module: "maps", function: "size", arity: 1 },
    BifEntry { module: "maps", function: "to_list", arity: 1 },
];

/// Whether the MFA is a verified direct-BIF override that should lower to `CallBif`
/// even when the corresponding OTP wrapper module (`erlang`, `maps`, `binary`)
/// is linked into the closed-world program.
pub fn is_direct_fast_bif(m: &str, f: &str, a: u32) -> bool {
    let mut lo = 0;
    let mut hi = DIRECT_FAST_BIF_COUNT;
    loop {
        if lo >= hi {
            break false;
        }
        let mid = lo + (hi - lo) / 2;
        let c = compare_direct_fast_bif(mid, m, f, a);
        if c < 0 {
            lo = mid + 1;
        } else if c > 0 {
            hi = mid;
        } else {
            break true;
        }
    }
}

/// Whether a call to `m:f/a` resolves to the BIF rather than to a module's export: an OTP BIF
/// (`is_otp_bif`, `BIFS`) or a direct-BIF override of an OTP library wrapper
/// (`is_direct_fast_bif`, `DIRECT_FAST_BIFS`). The one predicate for the BIF-first resolution:
/// `program::resolve_import`, `program::visible_exports` and beamrt's `module_info(exports)`
/// (which lists the rows of these two tables) read it; beamrt registers every name it accepts
/// (`beamrt/tests/bif_registry.rs`).
pub fn resolves_to_bif(m: &str, f: &str, a: u32) -> bool {
    if is_otp_bif(m, f, a) {
        true
    } else {
        is_direct_fast_bif(m, f, a)
    }
}

fn compare_bif_row(entry: BifEntry, module: &str, function: &str, arity: u32) -> i32 {
    let order = cmp_bytes(entry.module.as_bytes(), module.as_bytes());
    if order != 0 {
        return order;
    }
    let order = cmp_bytes(entry.function.as_bytes(), function.as_bytes());
    if order != 0 {
        return order;
    }
    if (entry.arity as u32) < arity {
        -1
    } else if (entry.arity as u32) > arity {
        1
    } else {
        0
    }
}

fn compare_bif(index: usize, module: &str, function: &str, arity: u32) -> i32 {
    compare_bif_row(BIF_ROWS[index], module, function, arity)
}

fn compare_direct_fast_bif(index: usize, module: &str, function: &str, arity: u32) -> i32 {
    compare_bif_row(DIRECT_FAST_BIFS[index], module, function, arity)
}

/// Whether a call to `m:f/a` goes to the runtime's builtin before any export, on both sides: the
/// BIF-first names (`resolves_to_bif`) and the closed-world overrides
/// (`abi_names::is_closed_world_override`, which `program::resolve_import` sends through the
/// runtime resolver). beamrt's resolver looks up the BIF table first exactly for these names
/// (`exports.rs` `lookup_target_miss`); any other registered builtin is reached only when the
/// program has no export of that name (`exports.rs`
/// `registered_builtins_go_first_exactly_when_bif_first`). Placed after every extracted item of
/// this file so the extracted models' source lines do not move.
pub fn bif_first(m: &str, f: &str, a: u32) -> bool {
    resolves_to_bif(m, f, a) || crate::abi_names::is_closed_world_override(m, f, a)
}

/// A program's own export of `m:f/a` that is never a call or spawn target, so the lifter drops it
/// (`program::visible_exports`) and the reference semantics resolves it as outside the program
/// (`LiftSourceNames.bifShadowed` reads this same function): a closed-world override beamrt never
/// resolves to the export (`abi_names::is_override_shadowed`) or a BIF-first name
/// (`resolves_to_bif`).
pub fn export_shadowed(m: &str, f: &str, a: u32) -> bool {
    if crate::abi_names::is_override_shadowed(m, f, a) {
        true
    } else {
        resolves_to_bif(m, f, a)
    }
}

/// `export_shadowed` in build mode `mode`: the certified build (`build_mode::CERTIFIED_BUILD`) also
/// shadows `abi_names::is_certified_shadowed` (`prim_inet:send/2,3`, `code:ensure_loaded/1`),
/// whose export beamrt never enters in a certified image: the builtin is not admitted, so the gate
/// stops it before its `Exc::fallback()` (`R-RT-BIF-GATE`), and the export-first branch of
/// `ensure_loaded` needs a module with a pending `on_load`, which the certified build refuses
/// (`certified_no_on_load`). The certified build with CUT-SWITCH (`build_mode::CUT_SWITCH`) is a
/// certified build too: only its selection check differs. The lifter (`program::visible_exports`)
/// and the reference semantics (`LiftSourceNames.bifShadowed`) read this one function.
pub fn export_shadowed_mode(mode: u64, m: &str, f: &str, a: u32) -> bool {
    if export_shadowed(m, f, a) {
        true
    } else if mode & crate::build_mode::CERTIFIED_BUILD == crate::build_mode::CERTIFIED_BUILD {
        crate::abi_names::is_certified_shadowed(m, f, a)
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_fast_bifs_sorted_and_registered() {
        for i in 1..DIRECT_FAST_BIFS.len() {
            let prev = DIRECT_FAST_BIFS[i - 1];
            let cur = DIRECT_FAST_BIFS[i];
            assert!(
                compare_bif_row(prev, cur.module, cur.function, cur.arity as u32) < 0,
                "DIRECT_FAST_BIFS not strictly sorted at index {i}"
            );
        }
        for entry in DIRECT_FAST_BIFS {
            assert!(
                is_direct_fast_bif(entry.module, entry.function, entry.arity as u32),
                "lookup failed for {}:{}/{}",
                entry.module,
                entry.function,
                entry.arity
            );
            assert!(
                crate::abi_names::direct_bif::lookup(
                    entry.module,
                    entry.function,
                    entry.arity as usize,
                )
                .is_some(),
                "DIRECT_FAST_BIFS entry {}:{}/{} missing from direct_bif",
                entry.module,
                entry.function,
                entry.arity
            );
        }
        assert!(!is_direct_fast_bif("lists", "reverse", 1));
        assert!(!is_direct_fast_bif("maps", "get", 2));
        assert!(!is_direct_fast_bif("lists", "sort", 1));
    }

    /// A mode with every bit of `CERTIFIED_BUILD` is the certified build, with or without
    /// `CUT_SWITCH` (the CUT mode is asserted in `lib.rs`'s `cut_switch_is_off_in_the_strict_mode_and_fails_closed`):
    /// a mode with the `CERTIFIED` bit and no `OPT_VERIFY` keeps the certified-only shadows'
    /// exports, as the production build does.
    #[test]
    fn only_the_certified_build_shadows_the_certified_names() {
        use crate::build_mode::{CERTIFIED, CERTIFIED_BUILD};
        for (m, f, a) in [
            ("prim_inet", "send", 2),
            ("prim_inet", "send", 3),
            ("code", "ensure_loaded", 1),
        ] {
            assert!(export_shadowed_mode(CERTIFIED_BUILD, m, f, a), "{m}:{f}/{a}");
            assert!(!export_shadowed_mode(CERTIFIED, m, f, a), "{m}:{f}/{a}");
            assert!(!export_shadowed_mode(0, m, f, a), "{m}:{f}/{a}");
        }
    }
}
