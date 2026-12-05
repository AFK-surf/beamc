%% Standalone closed-world adapter for erts_debug pure-Erlang helpers in beamc executables.
%% Core erts_debug BIFs are dispatched directly to beamrt's ERTS_DEBUG_FAMILY; this module
%% supplies Erlang-level wrappers such as size/1.
%% Note: alloc_blocks_size/1 is intentionally omitted from -export and stub definitions so
%% static calls lower to Callee::Apply and resolve via bif::lookup_atoms into beamrt's
%% ERTS_DEBUG_FAMILY without modifying beamc-core's BIF table.
-module(erts_debug).
-export([size/1, size_shared/1, flat_size/1, same/2, copy_shared/2,
         unaligned_bitstring/2, map_info/1, dist_ext_to_term/2,
         dirty/3, dirty_cpu/2, dirty_io/2,
         set_internal_state/2, get_internal_state/1,
         instructions/0, interpreter_size/0, breakpoint/2, disassemble/1,
         lcnt_clear/0, lcnt_collect/0, lcnt_control/1, lcnt_control/2]).

size(Term) ->
    erts_debug:size_shared(Term).

%% BIF stubs (dispatched to beamrt ERTS_DEBUG_FAMILY).
size_shared(_) -> erlang:nif_error(undef).
flat_size(_) -> erlang:nif_error(undef).
same(_, _) -> erlang:nif_error(undef).
copy_shared(_, _) -> erlang:nif_error(undef).
unaligned_bitstring(_, _) -> erlang:nif_error(undef).
map_info(_) -> erlang:nif_error(undef).
dist_ext_to_term(_, _) -> erlang:nif_error(undef).
dirty(_, _, _) -> erlang:nif_error(undef).
dirty_cpu(_, _) -> erlang:nif_error(undef).
dirty_io(_, _) -> erlang:nif_error(undef).
set_internal_state(_, _) -> erlang:nif_error(undef).
get_internal_state(_) -> erlang:nif_error(undef).
instructions() -> erlang:nif_error(undef).
interpreter_size() -> erlang:nif_error(undef).
breakpoint(_, _) -> erlang:nif_error(undef).
disassemble(_) -> erlang:nif_error(undef).
lcnt_clear() -> erlang:nif_error(undef).
lcnt_collect() -> erlang:nif_error(undef).
lcnt_control(_) -> erlang:nif_error(undef).
lcnt_control(_, _) -> erlang:nif_error(undef).
