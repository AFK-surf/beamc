%% Standalone closed-world adapter for erts_debug pure-Erlang helpers in beamc executables.
%% All erts_debug BIFs are dispatched directly to beamrt's ERTS_DEBUG_FAMILY; this module
%% supplies the Erlang-level wrappers (size/1, alloc_blocks_size/1) backed by real beamrt
%% runtime accounting rather than ERTS-specific alloc_util system_info tuples.
-module(erts_debug).
-export([size/1, size_shared/1, flat_size/1, same/2, copy_shared/2,
         unaligned_bitstring/2, map_info/1, dist_ext_to_term/2,
         dirty/3, dirty_cpu/2, dirty_io/2,
         set_internal_state/2, get_internal_state/1,
         instructions/0, interpreter_size/0, breakpoint/2, disassemble/1,
         lcnt_clear/0, lcnt_collect/0, lcnt_control/1, lcnt_control/2,
         alloc_blocks_size/1]).

size(Term) ->
    erts_debug:size_shared(Term).

alloc_blocks_size(Type) when is_atom(Type) ->
    try erts_debug:get_internal_state({alloc_blocks_size, Type}) of
        Result -> Result
    catch
        error:undef ->
            case Type of
                ets_alloc ->
                    try erlang:memory(ets)
                    catch error:_ -> undefined
                    end;
                _ -> undefined
            end
    end;
alloc_blocks_size(_) ->
    error(badarg).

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
