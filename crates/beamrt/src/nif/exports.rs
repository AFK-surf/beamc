//! Table of every exported `enif_*` symbol (OTP 29 `erl_nif_api_funcs.h`, 180 functions).
//!
//! Referencing the table keeps every symbol linked into executables and
//! `libbeamrt.a`, so `dlopen`ed NIF libraries can resolve them dynamically.
//! Generated from the `#[no_mangle]` definitions; `exports_match_header` checks
//! it against `include/erl_nif.h`.

/// `(symbol name, address)` pairs.
pub struct ExportTable(pub [(&'static str, *const ()); 180]);
// SAFETY: function addresses are immutable.
unsafe impl Sync for ExportTable {}

#[used]
pub static ENIF_EXPORTS: ExportTable = ExportTable([
    ("enif_alloc", super::api::enif_alloc as *const ()),
    (
        "enif_alloc_binary",
        super::api::enif_alloc_binary as *const (),
    ),
    ("enif_alloc_env", super::api::enif_alloc_env as *const ()),
    (
        "enif_alloc_resource",
        super::api::enif_alloc_resource as *const (),
    ),
    (
        "enif_binary_to_term",
        super::api::enif_binary_to_term as *const (),
    ),
    ("enif_clear_env", super::api::enif_clear_env as *const ()),
    ("enif_compare", super::api::enif_compare as *const ()),
    (
        "enif_compare_monitors",
        super::api::enif_compare_monitors as *const (),
    ),
    (
        "enif_cond_broadcast",
        super::sync::enif_cond_broadcast as *const (),
    ),
    (
        "enif_cond_create",
        super::sync::enif_cond_create as *const (),
    ),
    (
        "enif_cond_destroy",
        super::sync::enif_cond_destroy as *const (),
    ),
    ("enif_cond_name", super::sync::enif_cond_name as *const ()),
    (
        "enif_cond_signal",
        super::sync::enif_cond_signal as *const (),
    ),
    ("enif_cond_wait", super::sync::enif_cond_wait as *const ()),
    (
        "enif_consume_timeslice",
        super::api::enif_consume_timeslice as *const (),
    ),
    (
        "enif_convert_time_unit",
        super::api::enif_convert_time_unit as *const (),
    ),
    ("enif_cpu_time", super::api::enif_cpu_time as *const ()),
    (
        "enif_demonitor_process",
        super::api::enif_demonitor_process as *const (),
    ),
    ("enif_dlopen", super::api::enif_dlopen as *const ()),
    ("enif_dlsym", super::api::enif_dlsym as *const ()),
    (
        "enif_dynamic_resource_call",
        super::api::enif_dynamic_resource_call as *const (),
    ),
    ("enif_equal_tids", super::sync::enif_equal_tids as *const ()),
    ("enif_fprintf", super::printf::enif_fprintf as *const ()),
    ("enif_free", super::api::enif_free as *const ()),
    ("enif_free_env", super::api::enif_free_env as *const ()),
    ("enif_free_iovec", super::ioq::enif_free_iovec as *const ()),
    ("enif_get_atom", super::api::enif_get_atom as *const ()),
    (
        "enif_get_atom_cache_index",
        super::api::enif_get_atom_cache_index as *const (),
    ),
    (
        "enif_get_atom_length",
        super::api::enif_get_atom_length as *const (),
    ),
    ("enif_get_double", super::api::enif_get_double as *const ()),
    ("enif_get_int", super::api::enif_get_int as *const ()),
    ("enif_get_int64", super::api::enif_get_int64 as *const ()),
    (
        "enif_get_list_cell",
        super::api::enif_get_list_cell as *const (),
    ),
    (
        "enif_get_list_length",
        super::api::enif_get_list_length as *const (),
    ),
    (
        "enif_get_local_pid",
        super::api::enif_get_local_pid as *const (),
    ),
    (
        "enif_get_local_port",
        super::api::enif_get_local_port as *const (),
    ),
    ("enif_get_long", super::api::enif_get_long as *const ()),
    (
        "enif_get_map_size",
        super::api::enif_get_map_size as *const (),
    ),
    (
        "enif_get_map_value",
        super::api::enif_get_map_value as *const (),
    ),
    (
        "enif_get_resource",
        super::api::enif_get_resource as *const (),
    ),
    ("enif_get_string", super::api::enif_get_string as *const ()),
    (
        "enif_get_string_length",
        super::api::enif_get_string_length as *const (),
    ),
    ("enif_get_tuple", super::api::enif_get_tuple as *const ()),
    ("enif_get_uint", super::api::enif_get_uint as *const ()),
    ("enif_get_uint64", super::api::enif_get_uint64 as *const ()),
    ("enif_get_ulong", super::api::enif_get_ulong as *const ()),
    ("enif_getenv", super::api::enif_getenv as *const ()),
    (
        "enif_has_pending_exception",
        super::api::enif_has_pending_exception as *const (),
    ),
    ("enif_hash", super::api::enif_hash as *const ()),
    (
        "enif_init_resource_type",
        super::api::enif_init_resource_type as *const (),
    ),
    (
        "enif_inspect_binary",
        super::api::enif_inspect_binary as *const (),
    ),
    (
        "enif_inspect_iolist_as_binary",
        super::api::enif_inspect_iolist_as_binary as *const (),
    ),
    (
        "enif_inspect_iovec",
        super::ioq::enif_inspect_iovec as *const (),
    ),
    ("enif_ioq_create", super::ioq::enif_ioq_create as *const ()),
    ("enif_ioq_deq", super::ioq::enif_ioq_deq as *const ()),
    (
        "enif_ioq_destroy",
        super::ioq::enif_ioq_destroy as *const (),
    ),
    (
        "enif_ioq_enq_binary",
        super::ioq::enif_ioq_enq_binary as *const (),
    ),
    ("enif_ioq_enqv", super::ioq::enif_ioq_enqv as *const ()),
    ("enif_ioq_peek", super::ioq::enif_ioq_peek as *const ()),
    (
        "enif_ioq_peek_head",
        super::ioq::enif_ioq_peek_head as *const (),
    ),
    ("enif_ioq_size", super::ioq::enif_ioq_size as *const ()),
    ("enif_is_atom", super::api::enif_is_atom as *const ()),
    ("enif_is_binary", super::api::enif_is_binary as *const ()),
    (
        "enif_is_current_process_alive",
        super::api::enif_is_current_process_alive as *const (),
    ),
    (
        "enif_is_empty_list",
        super::api::enif_is_empty_list as *const (),
    ),
    (
        "enif_is_exception",
        super::api::enif_is_exception as *const (),
    ),
    ("enif_is_fun", super::api::enif_is_fun as *const ()),
    (
        "enif_is_identical",
        super::api::enif_is_identical as *const (),
    ),
    ("enif_is_list", super::api::enif_is_list as *const ()),
    ("enif_is_map", super::api::enif_is_map as *const ()),
    ("enif_is_number", super::api::enif_is_number as *const ()),
    ("enif_is_pid", super::api::enif_is_pid as *const ()),
    (
        "enif_is_pid_undefined",
        super::api::enif_is_pid_undefined as *const (),
    ),
    ("enif_is_port", super::api::enif_is_port as *const ()),
    (
        "enif_is_port_alive",
        super::api::enif_is_port_alive as *const (),
    ),
    (
        "enif_is_process_alive",
        super::api::enif_is_process_alive as *const (),
    ),
    ("enif_is_ref", super::api::enif_is_ref as *const ()),
    ("enif_is_tuple", super::api::enif_is_tuple as *const ()),
    (
        "enif_keep_resource",
        super::api::enif_keep_resource as *const (),
    ),
    ("enif_make_atom", super::api::enif_make_atom as *const ()),
    (
        "enif_make_atom_len",
        super::api::enif_make_atom_len as *const (),
    ),
    (
        "enif_make_badarg",
        super::api::enif_make_badarg as *const (),
    ),
    (
        "enif_make_binary",
        super::api::enif_make_binary as *const (),
    ),
    ("enif_make_copy", super::api::enif_make_copy as *const ()),
    (
        "enif_make_double",
        super::api::enif_make_double as *const (),
    ),
    (
        "enif_make_existing_atom",
        super::api::enif_make_existing_atom as *const (),
    ),
    (
        "enif_make_existing_atom_len",
        super::api::enif_make_existing_atom_len as *const (),
    ),
    ("enif_make_int", super::api::enif_make_int as *const ()),
    ("enif_make_int64", super::api::enif_make_int64 as *const ()),
    ("enif_make_list", super::api::enif_make_list as *const ()),
    (
        "enif_make_list_cell",
        super::api::enif_make_list_cell as *const (),
    ),
    (
        "enif_make_list_from_array",
        super::api::enif_make_list_from_array as *const (),
    ),
    ("enif_make_long", super::api::enif_make_long as *const ()),
    (
        "enif_make_map_from_arrays",
        super::api::enif_make_map_from_arrays as *const (),
    ),
    (
        "enif_make_map_put",
        super::api::enif_make_map_put as *const (),
    ),
    (
        "enif_make_map_remove",
        super::api::enif_make_map_remove as *const (),
    ),
    (
        "enif_make_map_update",
        super::api::enif_make_map_update as *const (),
    ),
    (
        "enif_make_monitor_term",
        super::api::enif_make_monitor_term as *const (),
    ),
    (
        "enif_make_new_atom",
        super::api::enif_make_new_atom as *const (),
    ),
    (
        "enif_make_new_atom_len",
        super::api::enif_make_new_atom_len as *const (),
    ),
    (
        "enif_make_new_binary",
        super::api::enif_make_new_binary as *const (),
    ),
    (
        "enif_make_new_map",
        super::api::enif_make_new_map as *const (),
    ),
    ("enif_make_ref", super::api::enif_make_ref as *const ()),
    (
        "enif_make_resource",
        super::api::enif_make_resource as *const (),
    ),
    (
        "enif_make_resource_binary",
        super::api::enif_make_resource_binary as *const (),
    ),
    (
        "enif_make_reverse_list",
        super::api::enif_make_reverse_list as *const (),
    ),
    (
        "enif_make_string",
        super::api::enif_make_string as *const (),
    ),
    (
        "enif_make_string_len",
        super::api::enif_make_string_len as *const (),
    ),
    (
        "enif_make_sub_binary",
        super::api::enif_make_sub_binary as *const (),
    ),
    ("enif_make_tuple", super::api::enif_make_tuple as *const ()),
    (
        "enif_make_tuple_from_array",
        super::api::enif_make_tuple_from_array as *const (),
    ),
    ("enif_make_uint", super::api::enif_make_uint as *const ()),
    (
        "enif_make_uint64",
        super::api::enif_make_uint64 as *const (),
    ),
    ("enif_make_ulong", super::api::enif_make_ulong as *const ()),
    (
        "enif_make_unique_integer",
        super::api::enif_make_unique_integer as *const (),
    ),
    (
        "enif_map_iterator_create",
        super::api::enif_map_iterator_create as *const (),
    ),
    (
        "enif_map_iterator_destroy",
        super::api::enif_map_iterator_destroy as *const (),
    ),
    (
        "enif_map_iterator_get_pair",
        super::api::enif_map_iterator_get_pair as *const (),
    ),
    (
        "enif_map_iterator_is_head",
        super::api::enif_map_iterator_is_head as *const (),
    ),
    (
        "enif_map_iterator_is_tail",
        super::api::enif_map_iterator_is_tail as *const (),
    ),
    (
        "enif_map_iterator_next",
        super::api::enif_map_iterator_next as *const (),
    ),
    (
        "enif_map_iterator_prev",
        super::api::enif_map_iterator_prev as *const (),
    ),
    (
        "enif_max_atom_cache_index",
        super::api::enif_max_atom_cache_index as *const (),
    ),
    (
        "enif_monitor_process",
        super::api::enif_monitor_process as *const (),
    ),
    (
        "enif_monotonic_time",
        super::api::enif_monotonic_time as *const (),
    ),
    (
        "enif_mutex_create",
        super::sync::enif_mutex_create as *const (),
    ),
    (
        "enif_mutex_destroy",
        super::sync::enif_mutex_destroy as *const (),
    ),
    ("enif_mutex_lock", super::sync::enif_mutex_lock as *const ()),
    ("enif_mutex_name", super::sync::enif_mutex_name as *const ()),
    (
        "enif_mutex_trylock",
        super::sync::enif_mutex_trylock as *const (),
    ),
    (
        "enif_mutex_unlock",
        super::sync::enif_mutex_unlock as *const (),
    ),
    ("enif_now_time", super::api::enif_now_time as *const ()),
    (
        "enif_open_resource_type",
        super::api::enif_open_resource_type as *const (),
    ),
    (
        "enif_open_resource_type_x",
        super::api::enif_open_resource_type_x as *const (),
    ),
    (
        "enif_port_command",
        super::api::enif_port_command as *const (),
    ),
    ("enif_priv_data", super::api::enif_priv_data as *const ()),
    (
        "enif_raise_exception",
        super::api::enif_raise_exception as *const (),
    ),
    ("enif_realloc", super::api::enif_realloc as *const ()),
    (
        "enif_realloc_binary",
        super::api::enif_realloc_binary as *const (),
    ),
    (
        "enif_release_binary",
        super::api::enif_release_binary as *const (),
    ),
    (
        "enif_release_resource",
        super::api::enif_release_resource as *const (),
    ),
    (
        "enif_rwlock_create",
        super::sync::enif_rwlock_create as *const (),
    ),
    (
        "enif_rwlock_destroy",
        super::sync::enif_rwlock_destroy as *const (),
    ),
    (
        "enif_rwlock_name",
        super::sync::enif_rwlock_name as *const (),
    ),
    (
        "enif_rwlock_rlock",
        super::sync::enif_rwlock_rlock as *const (),
    ),
    (
        "enif_rwlock_runlock",
        super::sync::enif_rwlock_runlock as *const (),
    ),
    (
        "enif_rwlock_rwlock",
        super::sync::enif_rwlock_rwlock as *const (),
    ),
    (
        "enif_rwlock_rwunlock",
        super::sync::enif_rwlock_rwunlock as *const (),
    ),
    (
        "enif_rwlock_tryrlock",
        super::sync::enif_rwlock_tryrlock as *const (),
    ),
    (
        "enif_rwlock_tryrwlock",
        super::sync::enif_rwlock_tryrwlock as *const (),
    ),
    (
        "enif_schedule_nif",
        super::api::enif_schedule_nif as *const (),
    ),
    ("enif_select", super::select::enif_select as *const ()),
    ("enif_select_x", super::select::enif_select_x as *const ()),
    ("enif_self", super::api::enif_self as *const ()),
    ("enif_send", super::api::enif_send as *const ()),
    ("enif_set_option", super::api::enif_set_option as *const ()),
    (
        "enif_set_pid_undefined",
        super::api::enif_set_pid_undefined as *const (),
    ),
    (
        "enif_sizeof_resource",
        super::api::enif_sizeof_resource as *const (),
    ),
    ("enif_snprintf", super::printf::enif_snprintf as *const ()),
    (
        "enif_system_info",
        super::api::enif_system_info as *const (),
    ),
    ("enif_term_size", super::api::enif_term_size as *const ()),
    (
        "enif_term_to_binary",
        super::api::enif_term_to_binary as *const (),
    ),
    ("enif_term_type", super::api::enif_term_type as *const ()),
    (
        "enif_thread_create",
        super::sync::enif_thread_create as *const (),
    ),
    (
        "enif_thread_exit",
        super::sync::enif_thread_exit as *const (),
    ),
    (
        "enif_thread_join",
        super::sync::enif_thread_join as *const (),
    ),
    (
        "enif_thread_name",
        super::sync::enif_thread_name as *const (),
    ),
    (
        "enif_thread_opts_create",
        super::sync::enif_thread_opts_create as *const (),
    ),
    (
        "enif_thread_opts_destroy",
        super::sync::enif_thread_opts_destroy as *const (),
    ),
    (
        "enif_thread_self",
        super::sync::enif_thread_self as *const (),
    ),
    (
        "enif_thread_type",
        super::api::enif_thread_type as *const (),
    ),
    (
        "enif_time_offset",
        super::api::enif_time_offset as *const (),
    ),
    ("enif_tsd_get", super::sync::enif_tsd_get as *const ()),
    (
        "enif_tsd_key_create",
        super::sync::enif_tsd_key_create as *const (),
    ),
    (
        "enif_tsd_key_destroy",
        super::sync::enif_tsd_key_destroy as *const (),
    ),
    ("enif_tsd_set", super::sync::enif_tsd_set as *const ()),
    ("enif_vfprintf", super::printf::enif_vfprintf as *const ()),
    ("enif_vsnprintf", super::printf::enif_vsnprintf as *const ()),
    (
        "enif_whereis_pid",
        super::api::enif_whereis_pid as *const (),
    ),
    (
        "enif_whereis_port",
        super::api::enif_whereis_port as *const (),
    ),
]);
