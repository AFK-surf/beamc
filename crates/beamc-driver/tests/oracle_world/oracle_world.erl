%% beamrt against OTP 29.1.2 for the oracles `Runtime.invokeBif`, `send` and `wait`
%% (TCB-ORACLE): the builtins certified code may call (`mach_verify::linear::table::ADMITTED`),
%% every kind of destination of a send, every kind of timeout of a wait.
%%
%% Prints records: `{'case',Key}` and then what was observed, on lines of its own. A builtin's key is
%% {"Module:Function/Arity", Label, Form}, the form of the call:
%%   s  the call is written at the call site and its result used;   t  the same in tail position;
%%   a  `apply/3` with the module and function known only at run time.
%% `oracle_world.expected` is what OTP 29.1.2 prints (`scripts/specfuzz/oracle-world.sh`), compared
%% record by record (`oracle_world_tests.rs`). With ORACLE_HALT=N only the N-th halt case runs: it ends
%% the program, so its exit status and output are the record.
-module(oracle_world).
-export([main/0, id/1]).

main() ->
    case os:getenv("ORACLE_HALT") of
        false ->
            %% not in the first process: OTP's traps exits
            {P, Ref} = spawn_monitor(fun() ->
                                             module_info_cases(), display_cases(), halt_badarg_cases(), load_nif_cases(),
                                             nif_error_cases(), exit_cases(), error_cases(), throw_cases(), atom_to_list_cases(), exact_cases(), monotonic_time_cases(),
                                             table_cases(), alias_cases(), system_time_cases(),
                                             remove_cases(), insert_cases(), member_cases(), put_cases(), lookup_cases(), get_cases(),
                                             whereis_cases(), dictionary_cases(), node_cases(), bitwise_cases(), yielding_cases(), more_yielding_cases(), head_cases(), self_cases(), text_and_map_cases(), term_cases(), key_cases(), table_making_cases(), make_ref_cases(), pure_tuple_map_cases(), batch14_cases(), send_cases(), wait_cases()
                                     end),
            receive {'DOWN', Ref, process, P, normal} -> erlang:display({'case', 'end'}) end;
        N -> erlang:display(before_halt), halt_case(list_to_integer(N))
    end.

id(X) -> X.

%% ---- the three forms; a function by its name, by `{Module, Name}` if two modules have it

bif(F, As, s) -> R = s(F, As), {r, R};
bif(F, As, t) -> {r, t(F, As)};
bif({M, F}, As, a) -> {r, apply(id(M), id(F), As)};
bif(F, As, a) -> {r, apply(id(module(F)), id(name(F)), As)}.

%% (`member` is `ets:member/2`)
name(list_member) -> member;
name(F) -> F.

module(whereis) -> ets;
module(safe_fixtable) -> ets;
module(system_time) -> os;
module(remove) -> maps;
module(insert) -> ets;
module(member) -> ets;
module(lookup) -> ets;
module(get) -> persistent_term;
module(lookup_element) -> ets;
module(put) -> persistent_term;
module(list_member) -> lists;
module(reverse) -> lists;
module(keyfind) -> lists;
module(keymember) -> lists;
module(merge) -> maps;
module(keys) -> maps;
module(from_list) -> maps;
module(keysearch) -> lists;
module(_) -> erlang.

s(get_module_info, [M]) -> R = erlang:get_module_info(M), id(R);
s(get_module_info, [M, I]) -> R = erlang:get_module_info(M, I), id(R);
s(display, [T]) -> R = erlang:display(T), id(R);
s(halt, [S, O]) -> R = erlang:halt(S, O), id(R);
s(nif_error, [T]) -> R = erlang:nif_error(T), id(R);
s(exit, [T]) -> R = erlang:exit(T), id(R);
s(error, [T]) -> R = erlang:error(T), id(R);
s(error, [T, As]) -> R = erlang:error(T, As), id(R);
s(error, [T, As, O]) -> R = erlang:error(T, As, O), id(R);
s(throw, [T]) -> R = erlang:throw(T), id(R);
s(atom_to_list, [A]) -> R = erlang:atom_to_list(A), id(R);
s('=:=', [X, Y]) -> R = erlang:'=:='(X, Y), id(R);
s('=/=', [X, Y]) -> R = erlang:'=/='(X, Y), id(R);
s(monotonic_time, [U]) -> R = erlang:monotonic_time(U), id(R);
s(whereis, [N]) -> R = ets:whereis(N), id(R);
s(safe_fixtable, [T, B]) -> R = ets:safe_fixtable(T, B), id(R);
s(alias, [O]) -> R = erlang:alias(O), id(R);
s(system_time, [U]) -> R = os:system_time(U), id(R);
s(remove, [K, M]) -> R = maps:remove(K, M), id(R);
s(insert, [T, O]) -> R = ets:insert(T, O), id(R);
s(member, [T, K]) -> R = ets:member(T, K), id(R);
s(put, [K, V]) -> R = persistent_term:put(K, V), id(R);
s(lookup, [T, K]) -> R = ets:lookup(T, K), id(R);
s(lookup_element, [T, K, P]) -> R = ets:lookup_element(T, K, P), id(R);
s(get, [K]) -> R = persistent_term:get(K), id(R);
s(get, [K, D]) -> R = persistent_term:get(K, D), id(R);
s({erlang, whereis}, [N]) -> R = erlang:whereis(N), id(R);
s({erlang, get}, [K]) -> R = erlang:get(K), id(R);
s({erlang, node}, []) -> R = erlang:node(), id(R);
s({erlang, nodes}, []) -> R = erlang:nodes(), id(R);
s({erlang, node}, [T]) -> R = erlang:node(T), id(R);
s({erlang, 'band'}, [X, Y]) -> R = erlang:'band'(X, Y), id(R);
s({erlang, 'bor'}, [X, Y]) -> R = erlang:'bor'(X, Y), id(R);
s({erlang, 'bxor'}, [X, Y]) -> R = erlang:'bxor'(X, Y), id(R);
s('++', [A, B]) -> R = erlang:'++'(A, B), id(R);
s(list_member, [X, L]) -> R = lists:member(X, L), id(R);
s(reverse, [L, T]) -> R = lists:reverse(L, T), id(R);
s(keyfind, [K, N, L]) -> R = lists:keyfind(K, N, L), id(R);
s(length, [L]) -> R = erlang:length(L), id(R);
s(integer_to_list, [I]) -> R = erlang:integer_to_list(I), id(R);
s('--', [A, B]) -> R = erlang:'--'(A, B), id(R);
s('bsl', [X, Y]) -> R = erlang:'bsl'(X, Y), id(R);
s('bsr', [X, Y]) -> R = erlang:'bsr'(X, Y), id(R);
s('div', [X, Y]) -> R = erlang:'div'(X, Y), id(R);
s(merge, [A, B]) -> R = maps:merge(A, B), id(R);
s(keymember, [K, N, L]) -> R = lists:keymember(K, N, L), id(R);
s(binary_to_list, [B]) -> R = erlang:binary_to_list(B), id(R);
s(list_to_binary, [L]) -> R = erlang:list_to_binary(L), id(R);
s({erlang, hd}, [L]) -> R = erlang:hd(L), id(R);
s({erlang, self}, []) -> R = erlang:self(), id(R);
s(list_to_atom, [L]) -> R = erlang:list_to_atom(L), id(R);
s(is_atom, [X]) -> R = erlang:is_atom(X), id(R);
s(byte_size, [B]) -> R = erlang:byte_size(B), id(R);
s('-', [X]) -> R = erlang:'-'(X), id(R);
s('-', [X, Y]) -> R = erlang:'-'(X, Y), id(R);
s(float_to_list, [X]) -> R = erlang:float_to_list(X), id(R);
s({erts_internal, binary_to_integer}, [B, N]) -> R = erts_internal:binary_to_integer(B, N), id(R);
s({ets, first}, [T]) -> R = ets:first(T), id(R);
s({ets, next}, [T, K]) -> R = ets:next(T, K), id(R);
s({ets, delete}, [T, K]) -> R = ets:delete(T, K), id(R);
s({ets, delete_object}, [T, O]) -> R = ets:delete_object(T, O), id(R);
s({ets, new}, [N, O]) -> R = ets:new(N, O), id(R);
s('rem', [X, Y]) -> R = erlang:'rem'(X, Y), id(R);
s(iolist_to_binary, [X]) -> R = erlang:iolist_to_binary(X), id(R);
s(integer_to_list, [X, Y]) -> R = erlang:integer_to_list(X, Y), id(R);
s(keys, [X]) -> R = maps:keys(X), id(R);
s(from_list, [X]) -> R = maps:from_list(X), id(R);
s(keysearch, [X, Y, Z]) -> R = lists:keysearch(X, Y, Z), id(R);
s({erlang, make_ref}, []) -> R = erlang:make_ref(), id(R);
s({erlang, element}, [I, T]) -> R = erlang:element(I, T), id(R);
s({erlang, tuple_size}, [T]) -> R = erlang:tuple_size(T), id(R);
s({erlang, map_size}, [M]) -> R = erlang:map_size(M), id(R);
s({erlang, map_get}, [K, M]) -> R = erlang:map_get(K, M), id(R);
s({erlang, is_map_key}, [K, M]) -> R = erlang:is_map_key(K, M), id(R);
s({maps, find}, [K, M]) -> R = maps:find(K, M), id(R);
s({maps, put}, [K, V, M]) -> R = maps:put(K, V, M), id(R);
s({maps, take}, [K, M]) -> R = maps:take(K, M), id(R);
s({erlang, '>='}, [X, Y]) -> R = erlang:'>='(X, Y), id(R);
s({erlang, max}, [X, Y]) -> R = erlang:max(X, Y), id(R);
s({erlang, min}, [X, Y]) -> R = erlang:min(X, Y), id(R);
s({erlang, '+'}, [X, Y]) -> R = erlang:'+'(X, Y), id(R);
s({erlang, '*'}, [X, Y]) -> R = erlang:'*'(X, Y), id(R);
s({erlang, 'not'}, [X]) -> R = erlang:'not'(X), id(R);
s({erlang, split_binary}, [B, P]) -> R = erlang:split_binary(B, P), id(R);
s({ets, match}, [T, P]) -> R = ets:match(T, P), id(R);
s({ets, select}, [T, M]) -> R = ets:select(T, M), id(R);
s({erlang, abs}, [X]) -> R = erlang:abs(X), id(R);
s({erlang, monotonic_time}, []) -> R = erlang:monotonic_time(), id(R);
s({ets, info}, [T, K]) -> R = ets:info(T, K), id(R);
s({erlang, tl}, [L]) -> R = erlang:tl(L), id(R);
s({erlang, bit_size}, [B]) -> R = erlang:bit_size(B), id(R);
s({erlang, setelement}, [I, T, V]) -> R = erlang:setelement(I, T, V), id(R);
s({maps, is_key}, [K, M]) -> R = maps:is_key(K, M), id(R);
s({maps, update}, [K, V, M]) -> R = maps:update(K, V, M), id(R);
s({erlang, 'bnot'}, [X]) -> R = erlang:'bnot'(X), id(R);
s({erlang, 'and'}, [X, Y]) -> R = erlang:'and'(X, Y), id(R);
s({erlang, 'or'}, [X, Y]) -> R = erlang:'or'(X, Y), id(R);
s({erlang, 'xor'}, [X, Y]) -> R = erlang:'xor'(X, Y), id(R);
s({erlang, float}, [X]) -> R = erlang:float(X), id(R);
s({erlang, trunc}, [X]) -> R = erlang:trunc(X), id(R);
s({erlang, round}, [X]) -> R = erlang:round(X), id(R);
s({erlang, ceil}, [X]) -> R = erlang:ceil(X), id(R);
s({erlang, floor}, [X]) -> R = erlang:floor(X), id(R);
s({erlang, size}, [X]) -> R = erlang:size(X), id(R);
s({erlang, '=='}, [X, Y]) -> R = erlang:'=='(X, Y), id(R);
s({erlang, '/='}, [X, Y]) -> R = erlang:'/='(X, Y), id(R);
s({erlang, '<'}, [X, Y]) -> R = erlang:'<'(X, Y), id(R);
s({erlang, '=<'}, [X, Y]) -> R = erlang:'=<'(X, Y), id(R);
s({erlang, '>'}, [X, Y]) -> R = erlang:'>'(X, Y), id(R);
s({erlang, is_binary}, [X]) -> R = erlang:is_binary(X), id(R);
s({erlang, is_bitstring}, [X]) -> R = erlang:is_bitstring(X), id(R);
s({erlang, is_boolean}, [X]) -> R = erlang:is_boolean(X), id(R);
s({erlang, is_float}, [X]) -> R = erlang:is_float(X), id(R);
s({erlang, is_function}, [X]) -> R = erlang:is_function(X), id(R);
s({erlang, is_integer}, [X]) -> R = erlang:is_integer(X), id(R);
s({erlang, is_list}, [X]) -> R = erlang:is_list(X), id(R);
s({erlang, is_map}, [X]) -> R = erlang:is_map(X), id(R);
s({erlang, is_number}, [X]) -> R = erlang:is_number(X), id(R);
s({erlang, is_pid}, [X]) -> R = erlang:is_pid(X), id(R);
s({erlang, is_port}, [X]) -> R = erlang:is_port(X), id(R);
s({erlang, is_reference}, [X]) -> R = erlang:is_reference(X), id(R);
s({erlang, is_tuple}, [X]) -> R = erlang:is_tuple(X), id(R);
s({erlang, is_function}, [X, A]) -> R = erlang:is_function(X, A), id(R);
s({erlang, is_record}, [X, T]) -> R = erlang:is_record(X, T), id(R);
s({erlang, is_record}, [X, T, S]) -> R = erlang:is_record(X, T, S), id(R);
s({erlang, is_integer}, [X, L, U]) -> R = erlang:is_integer(X, L, U), id(R);
s({erlang, '+'}, [X]) -> R = erlang:'+'(X), id(R);
s({erlang, '/'}, [X, Y]) -> R = erlang:'/'(X, Y), id(R);
s({erlang, binary_part}, [B, S, L]) -> R = erlang:binary_part(B, S, L), id(R);
s({erlang, insert_element}, [I, T, V]) -> R = erlang:insert_element(I, T, V), id(R);
s({erlang, delete_element}, [I, T]) -> R = erlang:delete_element(I, T), id(R);
s({maps, get}, [K, M]) -> R = maps:get(K, M), id(R);
s({binary, first}, [B]) -> R = binary:first(B), id(R);
s({binary, last}, [B]) -> R = binary:last(B), id(R);
s({binary, at}, [B, I]) -> R = binary:at(B, I), id(R);
s({binary, part}, [B, P]) -> R = binary:part(B, P), id(R);
s({binary, part}, [B, S, L]) -> R = binary:part(B, S, L), id(R);
s({erts_internal, cmp_term}, [A, B]) -> R = erts_internal:cmp_term(A, B), id(R);
s({math, sqrt}, [X]) -> R = math:sqrt(X), id(R);
s({math, floor}, [X]) -> R = math:floor(X), id(R);
s({math, ceil}, [X]) -> R = math:ceil(X), id(R);
s({math, log}, [X]) -> R = math:log(X), id(R);
s({math, log2}, [X]) -> R = math:log2(X), id(R);
s({math, log10}, [X]) -> R = math:log10(X), id(R);
s({math, exp}, [X]) -> R = math:exp(X), id(R);
s({math, pow}, [X, Y]) -> R = math:pow(X, Y), id(R);
s({erlang, binary_part}, [B, P]) -> R = erlang:binary_part(B, P), id(R);
s({erlang, float_to_binary}, [F]) -> R = erlang:float_to_binary(F), id(R);
s({erlang, float_to_binary}, [F, O]) -> R = erlang:float_to_binary(F, O), id(R);
s({erlang, float_to_list}, [F, O]) -> R = erlang:float_to_list(F, O), id(R);
s({erlang, binary_to_float}, [B]) -> R = erlang:binary_to_float(B), id(R);
s({erlang, list_to_float}, [L]) -> R = erlang:list_to_float(L), id(R);
s({erts_internal, time_unit}, []) -> R = erts_internal:time_unit(), id(R);
s({erts_internal, perf_counter_unit}, []) -> R = erts_internal:perf_counter_unit(), id(R);
s({erlang, integer_to_binary}, [X]) -> R = erlang:integer_to_binary(X), id(R);
s({erlang, integer_to_binary}, [X, B]) -> R = erlang:integer_to_binary(X, B), id(R);
s({erlang, atom_to_binary}, [A, E]) -> R = erlang:atom_to_binary(A, E), id(R);
s({binary, encode_unsigned}, [I]) -> R = binary:encode_unsigned(I), id(R);
s({binary, encode_unsigned}, [I, E]) -> R = binary:encode_unsigned(I, E), id(R);
s({binary, decode_unsigned}, [B]) -> R = binary:decode_unsigned(B), id(R);
s({binary, decode_unsigned}, [B, E]) -> R = binary:decode_unsigned(B, E), id(R);
s({binary, referenced_byte_size}, [B]) -> R = binary:referenced_byte_size(B), id(R);
s({unicode, bin_is_7bit}, [B]) -> R = unicode:bin_is_7bit(B), id(R);
s({erlang, binary_to_atom}, [B, E]) -> R = erlang:binary_to_atom(B, E), id(R);
s({erlang, binary_to_existing_atom}, [B, E]) -> R = erlang:binary_to_existing_atom(B, E), id(R);
s({erlang, list_to_existing_atom}, [L]) -> R = erlang:list_to_existing_atom(L), id(R);
s({erlang, system_time}, []) -> R = erlang:system_time(), id(R);
s({erlang, system_time}, [U]) -> R = erlang:system_time(U), id(R);
s({os, system_time}, []) -> R = os:system_time(), id(R);
s({erlang, timestamp}, []) -> R = erlang:timestamp(), id(R);
s({erlang, time_offset}, []) -> R = erlang:time_offset(), id(R);
s({erlang, time_offset}, [U]) -> R = erlang:time_offset(U), id(R);
s({os, timestamp}, []) -> R = os:timestamp(), id(R);
s({os, perf_counter}, []) -> R = os:perf_counter(), id(R);
s({erlang, iolist_size}, [X]) -> R = erlang:iolist_size(X), id(R);
s({erlang, iolist_to_iovec}, [X]) -> R = erlang:iolist_to_iovec(X), id(R);
s({binary, list_to_bin}, [X]) -> R = binary:list_to_bin(X), id(R);
s({erlang, binary_to_list}, [B, S, E]) -> R = erlang:binary_to_list(B, S, E), id(R);
s({erlang, bitstring_to_list}, [B]) -> R = erlang:bitstring_to_list(B), id(R);
s({maps, values}, [M]) -> R = maps:values(M), id(R);
s({erlang, md5}, [X]) -> R = erlang:md5(X), id(R);
s({erlang, crc32}, [X]) -> R = erlang:crc32(X), id(R);
s({erlang, crc32}, [S, X]) -> R = erlang:crc32(S, X), id(R);
s({erlang, adler32}, [X]) -> R = erlang:adler32(X), id(R);
s({erlang, adler32}, [S, X]) -> R = erlang:adler32(S, X), id(R);
s({erlang, tuple_to_list}, [T]) -> R = erlang:tuple_to_list(T), id(R);
s({erlang, unique_integer}, []) -> R = erlang:unique_integer(), id(R);
s({erlang, get}, []) -> R = erlang:get(), id(R);
s({ets, is_compiled_ms}, [X]) -> R = ets:is_compiled_ms(X), id(R);
s({maps, from_keys}, [Ks, V]) -> R = maps:from_keys(Ks, V), id(R);
s({erlang, make_tuple}, [N, D]) -> R = erlang:make_tuple(N, D), id(R);
s({erlang, make_tuple}, [N, D, I]) -> R = erlang:make_tuple(N, D, I), id(R);
s({binary, copy}, [B]) -> R = binary:copy(B), id(R);
s({binary, copy}, [B, N]) -> R = binary:copy(B, N), id(R);
s({erlang, phash2}, [X]) -> R = erlang:phash2(X), id(R);
s({erlang, phash2}, [X, Rng]) -> R = erlang:phash2(X, Rng), id(R);
s({erlang, phash}, [X, Rng]) -> R = erlang:phash(X, Rng), id(R);
s({erlang, external_size}, [X]) -> R = erlang:external_size(X), id(R);
s({erlang, external_size}, [X, Opts]) -> R = erlang:external_size(X, Opts), id(R);
s({ets, info}, [T]) -> R = ets:info(T), id(R);
s({ets, last}, [T]) -> R = ets:last(T), id(R);
s({ets, prev}, [T, K]) -> R = ets:prev(T, K), id(R);
s({ets, first_lookup}, [T]) -> R = ets:first_lookup(T), id(R);
s({ets, last_lookup}, [T]) -> R = ets:last_lookup(T), id(R);
s({ets, next_lookup}, [T, K]) -> R = ets:next_lookup(T, K), id(R);
s({ets, prev_lookup}, [T, K]) -> R = ets:prev_lookup(T, K), id(R);
s({ets, rename}, [T, N]) -> R = ets:rename(T, N), id(R);
s({ets, setopts}, [T, O]) -> R = ets:setopts(T, O), id(R);
s({atomics, get}, [Ref, Ix]) -> R = atomics:get(Ref, Ix), id(R);
s({atomics, put}, [Ref, Ix, V]) -> R = atomics:put(Ref, Ix, V), id(R);
s({atomics, add}, [Ref, Ix, V]) -> R = atomics:add(Ref, Ix, V), id(R);
s({atomics, add_get}, [Ref, Ix, V]) -> R = atomics:add_get(Ref, Ix, V), id(R);
s({atomics, exchange}, [Ref, Ix, V]) -> R = atomics:exchange(Ref, Ix, V), id(R);
s({erts_internal, counters_get}, [Ref, Ix]) -> R = erts_internal:counters_get(Ref, Ix), id(R);
s({erts_internal, counters_put}, [Ref, Ix, V]) -> R = erts_internal:counters_put(Ref, Ix, V), id(R);
s({ets, insert_new}, [T, O]) -> R = ets:insert_new(T, O), id(R);
s({ets, update_counter}, [T, K, Op]) -> R = ets:update_counter(T, K, Op), id(R);
s({ets, update_element}, [T, K, Es]) -> R = ets:update_element(T, K, Es), id(R);
s({ets, slot}, [T, I]) -> R = ets:slot(T, I), id(R);
s({ets, match_spec_compile}, [MS]) -> R = is_reference(ets:match_spec_compile(MS)), id(R);
s({erts_internal, counters_add}, [Ref, Ix, V]) -> R = erts_internal:counters_add(Ref, Ix, V), id(R);
s({erts_internal, map_next}, [I, M, A]) -> R = erts_internal:map_next(I, M, A), id(R);
s({erlang, unique_integer}, [Opts]) -> R = is_integer(erlang:unique_integer(Opts)), id(R);
s({erlang, append_element}, [T, E]) -> R = erlang:append_element(T, E), id(R);
s({erlang, decode_packet}, [Ty, B, O]) -> R = erlang:decode_packet(Ty, B, O), id(R);
s({binary, split}, [B, P]) -> R = binary:split(B, P), id(R);
s({binary, split}, [B, P, O]) -> R = binary:split(B, P, O), id(R);
s({binary, match}, [B, P]) -> R = binary:match(B, P), id(R);
s({binary, match}, [B, P, O]) -> R = binary:match(B, P, O), id(R);
s({binary, matches}, [B, P]) -> R = binary:matches(B, P), id(R);
s({binary, matches}, [B, P, O]) -> R = binary:matches(B, P, O), id(R);
s({binary, compile_pattern}, [P]) -> R = is_reference(element(2, binary:compile_pattern(P))), id(R);
s({ets, match_spec_run_r}, [L, MS, A]) -> R = ets:match_spec_run_r(L, MS, A), id(R);
s({erlang, term_to_binary}, [T]) -> R = erlang:term_to_binary(T), id(R);
s({erlang, term_to_binary}, [T, O]) -> R = erlang:term_to_binary(T, O), id(R);
s({erlang, term_to_iovec}, [T]) -> R = erlang:term_to_iovec(T), id(R);
s({erlang, term_to_iovec}, [T, O]) -> R = erlang:term_to_iovec(T, O), id(R);
s({ets, take}, [T, K]) -> R = ets:take(T, K), id(R);
s({erlang, system_info}, [K]) -> R = erlang:system_info(K), id(R);
s({os, getenv}, [K]) -> R = os:getenv(K), id(R);
s({erlang, module_loaded}, [M]) -> R = erlang:module_loaded(M), id(R);
s({file, native_name_encoding}, []) -> R = file:native_name_encoding(), id(R);
s({erlang, registered}, []) -> R = erlang:registered(), id(R);
s({erlang, processes}, []) -> R = erlang:processes(), id(R);
s({erlang, ports}, []) -> R = erlang:ports(), id(R);
s({erlang, has_prepared_code_on_load}, [M]) -> R = erlang:has_prepared_code_on_load(M), id(R);
s({erlang, display_string}, [D, S]) -> R = erlang:display_string(D, S), id(R);
s({erlang, list_to_tuple}, [L]) -> R = erlang:list_to_tuple(L), id(R);
s({unicode, characters_to_list}, [D, E]) -> R = unicode:characters_to_list(D, E), id(R);
s({erlang, function_exported}, [M, F, A]) -> R = erlang:function_exported(M, F, A), id(R);
s({unicode, characters_to_binary}, [D, E]) -> R = unicode:characters_to_binary(D, E), id(R);
s({erlang, pid_to_list}, [P]) -> R = erlang:pid_to_list(P), id(R);
s({erlang, port_to_list}, [P]) -> R = erlang:port_to_list(P), id(R);
s({erlang, is_builtin}, [M, F, A]) -> R = erlang:is_builtin(M, F, A), id(R);
s({erlang, md5_update}, [C, D]) -> R = erlang:md5_update(C, D), id(R);
s({erlang, nodes}, [A]) -> R = erlang:nodes(A), id(R);
s({erts_internal, list_to_integer}, [L, B]) -> R = erts_internal:list_to_integer(L, B), id(R);
s({erlang, loaded}, []) -> R = erlang:loaded(), id(R);
s({erlang, md5_final}, [C]) -> R = erlang:md5_final(C), id(R);
s({erlang, md5_init}, []) -> R = erlang:md5_init(), id(R);
s({erlang, nodes}, [A, O]) -> R = erlang:nodes(A, O), id(R);
s({erlang, pre_loaded}, []) -> R = erlang:pre_loaded(), id(R);
s({erlang, ref_to_list}, [Ref]) -> R = erlang:ref_to_list(Ref), id(R);
s({os, getpid}, []) -> R = os:getpid(), id(R);
s({net_kernel, dflag_unicode_io}, [P]) -> R = net_kernel:dflag_unicode_io(P), id(R);
s({io, printable_range}, []) -> R = io:printable_range(), id(R);
s({error_logger, warning_map}, []) -> R = error_logger:warning_map(), id(R);
s({string, list_to_float}, [L]) -> R = string:list_to_float(L), id(R);
s({re, run}, [S, P, O]) -> R = re:run(S, P, O), id(R);
s({re, run}, [S, P]) -> R = re:run(S, P), id(R);
s({erlang, cancel_timer}, [T]) -> R = erlang:cancel_timer(T), id(R);
s({erlang, read_timer}, [T]) -> R = erlang:read_timer(T), id(R);
s({erlang, fun_info}, [F, I]) -> R = erlang:fun_info(F, I), id(R);
s({erlang, fun_info_mfa}, [F]) -> R = erlang:fun_info_mfa(F), id(R).

t(get_module_info, [M]) -> erlang:get_module_info(M);
t(get_module_info, [M, I]) -> erlang:get_module_info(M, I);
t(display, [T]) -> erlang:display(T);
t(halt, [S, O]) -> erlang:halt(S, O);
t(nif_error, [T]) -> erlang:nif_error(T);
t(exit, [T]) -> erlang:exit(T);
t(error, [T]) -> erlang:error(T);
t(error, [T, As]) -> erlang:error(T, As);
t(error, [T, As, O]) -> erlang:error(T, As, O);
t(throw, [T]) -> erlang:throw(T);
t(atom_to_list, [A]) -> erlang:atom_to_list(A);
t('=:=', [X, Y]) -> erlang:'=:='(X, Y);
t('=/=', [X, Y]) -> erlang:'=/='(X, Y);
t(monotonic_time, [U]) -> erlang:monotonic_time(U);
t(whereis, [N]) -> ets:whereis(N);
t(safe_fixtable, [T, B]) -> ets:safe_fixtable(T, B);
t(alias, [O]) -> erlang:alias(O);
t(system_time, [U]) -> os:system_time(U);
t(remove, [K, M]) -> maps:remove(K, M);
t(insert, [T, O]) -> ets:insert(T, O);
t(member, [T, K]) -> ets:member(T, K);
t(put, [K, V]) -> persistent_term:put(K, V);
t(lookup, [T, K]) -> ets:lookup(T, K);
t(lookup_element, [T, K, P]) -> ets:lookup_element(T, K, P);
t(get, [K]) -> persistent_term:get(K);
t(get, [K, D]) -> persistent_term:get(K, D);
t({erlang, whereis}, [N]) -> erlang:whereis(N);
t({erlang, get}, [K]) -> erlang:get(K);
t({erlang, node}, []) -> erlang:node();
t({erlang, nodes}, []) -> erlang:nodes();
t({erlang, node}, [T]) -> erlang:node(T);
t({erlang, 'band'}, [X, Y]) -> erlang:'band'(X, Y);
t({erlang, 'bor'}, [X, Y]) -> erlang:'bor'(X, Y);
t({erlang, 'bxor'}, [X, Y]) -> erlang:'bxor'(X, Y);
t('++', [A, B]) -> erlang:'++'(A, B);
t(list_member, [X, L]) -> lists:member(X, L);
t(reverse, [L, T]) -> lists:reverse(L, T);
t(keyfind, [K, N, L]) -> lists:keyfind(K, N, L);
t(length, [L]) -> erlang:length(L);
t(integer_to_list, [I]) -> erlang:integer_to_list(I);
t('--', [A, B]) -> erlang:'--'(A, B);
t('bsl', [X, Y]) -> erlang:'bsl'(X, Y);
t('bsr', [X, Y]) -> erlang:'bsr'(X, Y);
t('div', [X, Y]) -> erlang:'div'(X, Y);
t(merge, [A, B]) -> maps:merge(A, B);
t(keymember, [K, N, L]) -> lists:keymember(K, N, L);
t(binary_to_list, [B]) -> erlang:binary_to_list(B);
t(list_to_binary, [L]) -> erlang:list_to_binary(L);
t({erlang, hd}, [L]) -> erlang:hd(L);
t({erlang, self}, []) -> erlang:self();
t(list_to_atom, [L]) -> erlang:list_to_atom(L);
t(is_atom, [X]) -> erlang:is_atom(X);
t(byte_size, [B]) -> erlang:byte_size(B);
t('-', [X]) -> erlang:'-'(X);
t('-', [X, Y]) -> erlang:'-'(X, Y);
t(float_to_list, [X]) -> erlang:float_to_list(X);
t({erts_internal, binary_to_integer}, [B, N]) -> erts_internal:binary_to_integer(B, N);
t({ets, first}, [T]) -> ets:first(T);
t({ets, next}, [T, K]) -> ets:next(T, K);
t({ets, delete}, [T, K]) -> ets:delete(T, K);
t({ets, delete_object}, [T, O]) -> ets:delete_object(T, O);
t({ets, new}, [N, O]) -> ets:new(N, O);
t('rem', [X, Y]) -> erlang:'rem'(X, Y);
t(iolist_to_binary, [X]) -> erlang:iolist_to_binary(X);
t(integer_to_list, [X, Y]) -> erlang:integer_to_list(X, Y);
t(keys, [X]) -> maps:keys(X);
t(from_list, [X]) -> maps:from_list(X);
t(keysearch, [X, Y, Z]) -> lists:keysearch(X, Y, Z);
t({erlang, make_ref}, []) -> erlang:make_ref();
t({erlang, element}, [I, T]) -> erlang:element(I, T);
t({erlang, tuple_size}, [T]) -> erlang:tuple_size(T);
t({erlang, map_size}, [M]) -> erlang:map_size(M);
t({erlang, map_get}, [K, M]) -> erlang:map_get(K, M);
t({erlang, is_map_key}, [K, M]) -> erlang:is_map_key(K, M);
t({maps, find}, [K, M]) -> maps:find(K, M);
t({maps, put}, [K, V, M]) -> maps:put(K, V, M);
t({maps, take}, [K, M]) -> maps:take(K, M);
t({erlang, '>='}, [X, Y]) -> erlang:'>='(X, Y);
t({erlang, max}, [X, Y]) -> erlang:max(X, Y);
t({erlang, min}, [X, Y]) -> erlang:min(X, Y);
t({erlang, '+'}, [X, Y]) -> erlang:'+'(X, Y);
t({erlang, '*'}, [X, Y]) -> erlang:'*'(X, Y);
t({erlang, 'not'}, [X]) -> erlang:'not'(X);
t({erlang, split_binary}, [B, P]) -> erlang:split_binary(B, P);
t({ets, match}, [T, P]) -> ets:match(T, P);
t({ets, select}, [T, M]) -> ets:select(T, M);
t({erlang, abs}, [X]) -> erlang:abs(X);
t({erlang, monotonic_time}, []) -> erlang:monotonic_time();
t({ets, info}, [T, K]) -> ets:info(T, K);
t({erlang, tl}, [L]) -> erlang:tl(L);
t({erlang, bit_size}, [B]) -> erlang:bit_size(B);
t({erlang, setelement}, [I, T, V]) -> erlang:setelement(I, T, V);
t({maps, is_key}, [K, M]) -> maps:is_key(K, M);
t({maps, update}, [K, V, M]) -> maps:update(K, V, M);
t({erlang, 'bnot'}, [X]) -> erlang:'bnot'(X);
t({erlang, 'and'}, [X, Y]) -> erlang:'and'(X, Y);
t({erlang, 'or'}, [X, Y]) -> erlang:'or'(X, Y);
t({erlang, 'xor'}, [X, Y]) -> erlang:'xor'(X, Y);
t({erlang, float}, [X]) -> erlang:float(X);
t({erlang, trunc}, [X]) -> erlang:trunc(X);
t({erlang, round}, [X]) -> erlang:round(X);
t({erlang, ceil}, [X]) -> erlang:ceil(X);
t({erlang, floor}, [X]) -> erlang:floor(X);
t({erlang, size}, [X]) -> erlang:size(X);
t({erlang, '=='}, [X, Y]) -> erlang:'=='(X, Y);
t({erlang, '/='}, [X, Y]) -> erlang:'/='(X, Y);
t({erlang, '<'}, [X, Y]) -> erlang:'<'(X, Y);
t({erlang, '=<'}, [X, Y]) -> erlang:'=<'(X, Y);
t({erlang, '>'}, [X, Y]) -> erlang:'>'(X, Y);
t({erlang, is_binary}, [X]) -> erlang:is_binary(X);
t({erlang, is_bitstring}, [X]) -> erlang:is_bitstring(X);
t({erlang, is_boolean}, [X]) -> erlang:is_boolean(X);
t({erlang, is_float}, [X]) -> erlang:is_float(X);
t({erlang, is_function}, [X]) -> erlang:is_function(X);
t({erlang, is_integer}, [X]) -> erlang:is_integer(X);
t({erlang, is_list}, [X]) -> erlang:is_list(X);
t({erlang, is_map}, [X]) -> erlang:is_map(X);
t({erlang, is_number}, [X]) -> erlang:is_number(X);
t({erlang, is_pid}, [X]) -> erlang:is_pid(X);
t({erlang, is_port}, [X]) -> erlang:is_port(X);
t({erlang, is_reference}, [X]) -> erlang:is_reference(X);
t({erlang, is_tuple}, [X]) -> erlang:is_tuple(X);
t({erlang, is_function}, [X, A]) -> erlang:is_function(X, A);
t({erlang, is_record}, [X, T]) -> erlang:is_record(X, T);
t({erlang, is_record}, [X, T, S]) -> erlang:is_record(X, T, S);
t({erlang, is_integer}, [X, L, U]) -> erlang:is_integer(X, L, U);
t({erlang, '+'}, [X]) -> erlang:'+'(X);
t({erlang, '/'}, [X, Y]) -> erlang:'/'(X, Y);
t({erlang, binary_part}, [B, S, L]) -> erlang:binary_part(B, S, L);
t({erlang, insert_element}, [I, T, V]) -> erlang:insert_element(I, T, V);
t({erlang, delete_element}, [I, T]) -> erlang:delete_element(I, T);
t({maps, get}, [K, M]) -> maps:get(K, M);
t({binary, first}, [B]) -> binary:first(B);
t({binary, last}, [B]) -> binary:last(B);
t({binary, at}, [B, I]) -> binary:at(B, I);
t({binary, part}, [B, P]) -> binary:part(B, P);
t({binary, part}, [B, S, L]) -> binary:part(B, S, L);
t({erts_internal, cmp_term}, [A, B]) -> erts_internal:cmp_term(A, B);
t({math, sqrt}, [X]) -> math:sqrt(X);
t({math, floor}, [X]) -> math:floor(X);
t({math, ceil}, [X]) -> math:ceil(X);
t({math, log}, [X]) -> math:log(X);
t({math, log2}, [X]) -> math:log2(X);
t({math, log10}, [X]) -> math:log10(X);
t({math, exp}, [X]) -> math:exp(X);
t({math, pow}, [X, Y]) -> math:pow(X, Y);
t({erlang, binary_part}, [B, P]) -> erlang:binary_part(B, P);
t({erlang, float_to_binary}, [F]) -> erlang:float_to_binary(F);
t({erlang, float_to_binary}, [F, O]) -> erlang:float_to_binary(F, O);
t({erlang, float_to_list}, [F, O]) -> erlang:float_to_list(F, O);
t({erlang, binary_to_float}, [B]) -> erlang:binary_to_float(B);
t({erlang, list_to_float}, [L]) -> erlang:list_to_float(L);
t({erts_internal, time_unit}, []) -> erts_internal:time_unit();
t({erts_internal, perf_counter_unit}, []) -> erts_internal:perf_counter_unit();
t({erlang, integer_to_binary}, [X]) -> erlang:integer_to_binary(X);
t({erlang, integer_to_binary}, [X, B]) -> erlang:integer_to_binary(X, B);
t({erlang, atom_to_binary}, [A, E]) -> erlang:atom_to_binary(A, E);
t({binary, encode_unsigned}, [I]) -> binary:encode_unsigned(I);
t({binary, encode_unsigned}, [I, E]) -> binary:encode_unsigned(I, E);
t({binary, decode_unsigned}, [B]) -> binary:decode_unsigned(B);
t({binary, decode_unsigned}, [B, E]) -> binary:decode_unsigned(B, E);
t({binary, referenced_byte_size}, [B]) -> binary:referenced_byte_size(B);
t({unicode, bin_is_7bit}, [B]) -> unicode:bin_is_7bit(B);
t({erlang, binary_to_atom}, [B, E]) -> erlang:binary_to_atom(B, E);
t({erlang, binary_to_existing_atom}, [B, E]) -> erlang:binary_to_existing_atom(B, E);
t({erlang, list_to_existing_atom}, [L]) -> erlang:list_to_existing_atom(L);
t({erlang, system_time}, []) -> erlang:system_time();
t({erlang, system_time}, [U]) -> erlang:system_time(U);
t({os, system_time}, []) -> os:system_time();
t({erlang, timestamp}, []) -> erlang:timestamp();
t({erlang, time_offset}, []) -> erlang:time_offset();
t({erlang, time_offset}, [U]) -> erlang:time_offset(U);
t({os, timestamp}, []) -> os:timestamp();
t({os, perf_counter}, []) -> os:perf_counter();
t({erlang, iolist_size}, [X]) -> erlang:iolist_size(X);
t({erlang, iolist_to_iovec}, [X]) -> erlang:iolist_to_iovec(X);
t({binary, list_to_bin}, [X]) -> binary:list_to_bin(X);
t({erlang, binary_to_list}, [B, S, E]) -> erlang:binary_to_list(B, S, E);
t({erlang, bitstring_to_list}, [B]) -> erlang:bitstring_to_list(B);
t({maps, values}, [M]) -> maps:values(M);
t({erlang, md5}, [X]) -> erlang:md5(X);
t({erlang, crc32}, [X]) -> erlang:crc32(X);
t({erlang, crc32}, [S, X]) -> erlang:crc32(S, X);
t({erlang, adler32}, [X]) -> erlang:adler32(X);
t({erlang, adler32}, [S, X]) -> erlang:adler32(S, X);
t({erlang, tuple_to_list}, [T]) -> erlang:tuple_to_list(T);
t({erlang, unique_integer}, []) -> erlang:unique_integer();
t({erlang, get}, []) -> erlang:get();
t({ets, is_compiled_ms}, [X]) -> ets:is_compiled_ms(X);
t({maps, from_keys}, [Ks, V]) -> maps:from_keys(Ks, V);
t({erlang, make_tuple}, [N, D]) -> erlang:make_tuple(N, D);
t({erlang, make_tuple}, [N, D, I]) -> erlang:make_tuple(N, D, I);
t({binary, copy}, [B]) -> binary:copy(B);
t({binary, copy}, [B, N]) -> binary:copy(B, N);
t({erlang, phash2}, [X]) -> erlang:phash2(X);
t({erlang, phash2}, [X, Rng]) -> erlang:phash2(X, Rng);
t({erlang, phash}, [X, Rng]) -> erlang:phash(X, Rng);
t({erlang, external_size}, [X]) -> erlang:external_size(X);
t({erlang, external_size}, [X, Opts]) -> erlang:external_size(X, Opts);
t({ets, info}, [T]) -> ets:info(T);
t({ets, last}, [T]) -> ets:last(T);
t({ets, prev}, [T, K]) -> ets:prev(T, K);
t({ets, first_lookup}, [T]) -> ets:first_lookup(T);
t({ets, last_lookup}, [T]) -> ets:last_lookup(T);
t({ets, next_lookup}, [T, K]) -> ets:next_lookup(T, K);
t({ets, prev_lookup}, [T, K]) -> ets:prev_lookup(T, K);
t({ets, rename}, [T, N]) -> ets:rename(T, N);
t({ets, setopts}, [T, O]) -> ets:setopts(T, O);
t({atomics, get}, [Ref, Ix]) -> atomics:get(Ref, Ix);
t({atomics, put}, [Ref, Ix, V]) -> atomics:put(Ref, Ix, V);
t({atomics, add}, [Ref, Ix, V]) -> atomics:add(Ref, Ix, V);
t({atomics, add_get}, [Ref, Ix, V]) -> atomics:add_get(Ref, Ix, V);
t({atomics, exchange}, [Ref, Ix, V]) -> atomics:exchange(Ref, Ix, V);
t({erts_internal, counters_get}, [Ref, Ix]) -> erts_internal:counters_get(Ref, Ix);
t({erts_internal, counters_put}, [Ref, Ix, V]) -> erts_internal:counters_put(Ref, Ix, V);
t({ets, insert_new}, [T, O]) -> ets:insert_new(T, O);
t({ets, update_counter}, [T, K, Op]) -> ets:update_counter(T, K, Op);
t({ets, update_element}, [T, K, Es]) -> ets:update_element(T, K, Es);
t({ets, slot}, [T, I]) -> ets:slot(T, I);
t({ets, match_spec_compile}, [MS]) -> is_reference(ets:match_spec_compile(MS));
t({erts_internal, counters_add}, [Ref, Ix, V]) -> erts_internal:counters_add(Ref, Ix, V);
t({erts_internal, map_next}, [I, M, A]) -> erts_internal:map_next(I, M, A);
t({erlang, unique_integer}, [Opts]) -> is_integer(erlang:unique_integer(Opts));
t({erlang, append_element}, [T, E]) -> erlang:append_element(T, E);
t({erlang, decode_packet}, [Ty, B, O]) -> erlang:decode_packet(Ty, B, O);
t({binary, split}, [B, P]) -> binary:split(B, P);
t({binary, split}, [B, P, O]) -> binary:split(B, P, O);
t({binary, match}, [B, P]) -> binary:match(B, P);
t({binary, match}, [B, P, O]) -> binary:match(B, P, O);
t({binary, matches}, [B, P]) -> binary:matches(B, P);
t({binary, matches}, [B, P, O]) -> binary:matches(B, P, O);
t({binary, compile_pattern}, [P]) -> is_reference(element(2, binary:compile_pattern(P)));
t({ets, match_spec_run_r}, [L, MS, A]) -> ets:match_spec_run_r(L, MS, A);
t({erlang, term_to_binary}, [T]) -> erlang:term_to_binary(T);
t({erlang, term_to_binary}, [T, O]) -> erlang:term_to_binary(T, O);
t({erlang, term_to_iovec}, [T]) -> erlang:term_to_iovec(T);
t({erlang, term_to_iovec}, [T, O]) -> erlang:term_to_iovec(T, O);
t({ets, take}, [T, K]) -> ets:take(T, K);
t({erlang, system_info}, [K]) -> erlang:system_info(K);
t({os, getenv}, [K]) -> os:getenv(K);
t({erlang, module_loaded}, [M]) -> erlang:module_loaded(M);
t({file, native_name_encoding}, []) -> file:native_name_encoding();
t({erlang, registered}, []) -> erlang:registered();
t({erlang, processes}, []) -> erlang:processes();
t({erlang, ports}, []) -> erlang:ports();
t({erlang, has_prepared_code_on_load}, [M]) -> erlang:has_prepared_code_on_load(M);
t({erlang, display_string}, [D, S]) -> erlang:display_string(D, S);
t({erlang, list_to_tuple}, [L]) -> erlang:list_to_tuple(L);
t({unicode, characters_to_list}, [D, E]) -> unicode:characters_to_list(D, E);
t({erlang, function_exported}, [M, F, A]) -> erlang:function_exported(M, F, A);
t({unicode, characters_to_binary}, [D, E]) -> unicode:characters_to_binary(D, E);
t({erlang, pid_to_list}, [P]) -> erlang:pid_to_list(P);
t({erlang, port_to_list}, [P]) -> erlang:port_to_list(P);
t({erlang, is_builtin}, [M, F, A]) -> erlang:is_builtin(M, F, A);
t({erlang, md5_update}, [C, D]) -> erlang:md5_update(C, D);
t({erlang, nodes}, [A]) -> erlang:nodes(A);
t({erts_internal, list_to_integer}, [L, B]) -> erts_internal:list_to_integer(L, B);
t({erlang, loaded}, []) -> erlang:loaded();
t({erlang, md5_final}, [C]) -> erlang:md5_final(C);
t({erlang, md5_init}, []) -> erlang:md5_init();
t({erlang, nodes}, [A, O]) -> erlang:nodes(A, O);
t({erlang, pre_loaded}, []) -> erlang:pre_loaded();
t({erlang, ref_to_list}, [Ref]) -> erlang:ref_to_list(Ref);
t({os, getpid}, []) -> os:getpid();
t({net_kernel, dflag_unicode_io}, [P]) -> net_kernel:dflag_unicode_io(P);
t({io, printable_range}, []) -> io:printable_range();
t({error_logger, warning_map}, []) -> error_logger:warning_map();
t({string, list_to_float}, [L]) -> string:list_to_float(L);
t({re, run}, [S, P, O]) -> re:run(S, P, O);
t({re, run}, [S, P]) -> re:run(S, P);
t({erlang, cancel_timer}, [T]) -> erlang:cancel_timer(T);
t({erlang, read_timer}, [T]) -> erlang:read_timer(T);
t({erlang, fun_info}, [F, I]) -> erlang:fun_info(F, I);
t({erlang, fun_info_mfa}, [F]) -> erlang:fun_info_mfa(F).

%% `{r, Result}` or `{Class, Reason}`
try_(F) -> try F() catch C:R -> {C, R} end.

record(Key, F) -> erlang:display({'case', Key}), erlang:display(try_(F)).

bifs(Name, F, Cases) ->
    [record({Name, Label, Form}, fun() -> bif(F, As, Form) end) || {Label, As} <- Cases, Form <- [s, t, a]].

%% ---- ADMITTED

module_info_cases() ->
    M = oracle_world_info,
    {1, [1]} = M:f(), %% OTP loads a module when it is first called
    %% OTP lists the exports in the order of its export table, which depends on what was called before
    [record({"erlang:get_module_info/1", loaded, Form},
            fun() -> {r, L} = bif(get_module_info, [M], Form), {r, [case I of {exports, Es} -> {exports, sort(Es)}; _ -> I end || I <- L]} end)
     || Form <- [s, t, a]],
    [record({"erlang:get_module_info/2", exports, Form}, fun() -> {r, Es} = bif(get_module_info, [M, exports], Form), {r, sort(Es)} end)
     || Form <- [s, t, a]],
    bifs("erlang:get_module_info/1", get_module_info,
         [{not_loaded, [no_such_module]}, {integer, [1]}, {string, ["lists"]}]),
    bifs("erlang:get_module_info/2", get_module_info,
         [{I, [M, I]} || I <- [module, functions, attributes, compile, md5, nifs, native_addresses, no_such_item]]
         ++ [{item_integer, [M, 1]}, {not_loaded, [no_such_module, exports]}, {module_integer, [1, exports]}]).

display_cases() ->
    bifs("erlang:display/1", display,
         [{atom, [hello]}, {quoted, ['Hello world']}, {escaped, ['a\n\t\'\\']}, {empty_atom, ['']}, {reserved, ['end']},
          {small, [-42]}, {big, [1 bsl 100]}, {neg_big, [-(1 bsl 64)]},
          {float, [1.5]}, {neg_zero, [-0.0]}, {float_small, [1.0e-10]}, {float_big, [1.7976931348623157e308]},
          {nil, [[]]}, {list, [[1, [2, a], {3}]]}, {improper, [[a, b | c]]}, {string, ["hi \"there\"\n"]}, {not_string, [[104, 105, 7]]},
          {tuple, [{}]}, {tuple_nested, [{a, {b, "c"}, <<"d">>}]}, {binary, [<<"bin\"ary">>]}, {binary_bytes, [<<0, 200, 10>>]},
          {empty_binary, [<<>>]}, {bits, [<<1, 5:3>>]}, {map, [#{1 => a, 2 => "b"}]}, {empty_map, [#{}]},
          {export_fun, [fun lists:map/2]}, {long, [[{I, I * I} || I <- seq(1, 300)]]}, {deep, [deep(2000, x)]}]).

halt_badarg_cases() ->
    bifs("erlang:halt/2", halt,
         [{negative, [-1, []]}, {neg_big, [-(1 bsl 70), []]}, {atom, [stop, []]}, {float, [1.0, []]}, {tuple, [{0}, []]},
          {improper_slogan, [[$a | b], []]}, {slogan_of_atoms, [[a], []]}, {options_atom, [0, flush]}, {option_atom, [0, [flush]]},
          {flush_integer, [0, [{flush, 1}]]}, {unknown_option, [0, [{wait, true}]]}, {improper_options, [0, [{flush, true} | x]]}]).

halt_case(N) ->
    As = element(N, {[0, []], [1, []], [255, []], [256, []], [(1 bsl 64) + 5, []], [7, [{flush, true}]], [8, [{flush, false}]],
                     [9, [{flush, false}, {flush, true}]], ["slogan", []], ["", []], [abort, []]}),
    %% every form in turn: 1..11 s, 101.. t, 201.. a would triple the runs; the form follows the number
    bif(halt, As, element(1 + N rem 3, {s, t, a})),
    erlang:display(after_halt).

load_nif_cases() ->
    Dir = case os:getenv("ORACLE_NIF_DIR") of false -> "/nonexistent"; D -> D end,
    N = "erlang:load_nif/2",
    %% the text of an error is the platform's
    Kind = fun({error, {K, Text}}) when is_atom(K) -> {r, {error, {K, is_list(Text)}}}; (X) -> {r, X} end,
    R = fun(Label, F) -> record({N, Label, all}, F) end,
    L = fun(Label, Form, Path, Info) -> record({N, Label, Form}, fun() -> Kind(oracle_world_nif:load(Form, Path, Info)) end) end,
    [L(Label, Form, Path, 0)
     || Form <- [s, t, a], {Label, Path} <- [{path_atom, not_a_path}, {path_binary, <<"x">>}, {path_improper, [$a | b]}, {path_of_atoms, [a]}]],
    %% the stub raises until a load succeeds
    R(nifs_item_before, fun() -> erlang:get_module_info(oracle_world_nif, nifs) end),
    R(stub_before, fun() -> oracle_world_nif:answer(1) end),
    [L(no_file, Form, "/nonexistent/oracle_world_nif", 0) || Form <- [s, t, a]],
    [L(load_fails, Form, Dir ++ "/oracle_world_nif", fail) || Form <- [s, t, a]],
    [L(other_module, Form, Dir ++ "/oracle_world_other", 0) || Form <- [s, t, a]],
    R(stub_after_failures, fun() -> oracle_world_nif:answer(1) end),
    L(loads, s, Dir ++ "/oracle_world_nif", 41),
    R(nifs_item, fun() -> erlang:get_module_info(oracle_world_nif, nifs) end),
    R(nif_after, fun() -> {oracle_world_nif:answer(1), oracle_world_nif:local_answer(2), apply(id(oracle_world_nif), id(answer), [3])} end),
    S = self(),
    spawn(fun() -> S ! {other_process, try_(fun() -> oracle_world_nif:answer(4) end)} end),
    R(nif_in_another_process, fun() -> receive {other_process, X} -> X end end),
    [L(reload, Form, Dir ++ "/oracle_world_nif", 50) || Form <- [s, t, a]],
    R(nif_after_reload, fun() -> oracle_world_nif:answer(1) end).

nif_error_cases() ->
    Big = seq(1, 1000),
    [begin
         Key = {"erlang:nif_error/1", Label, Form},
         record(Key, fun() -> bif(nif_error, [T], Form) end),
         %% the reason is the argument, and the call is on top of the trace
         erlang:display(try bif(nif_error, [T], Form) catch error:T2:Trace -> top(T, T2, Trace) end)
     end || {Label, T} <- [{atom, undef}, {tuple, {not_loaded, [{line, 1}]}}, {string, "text"}, {big_list, Big}], Form <- [s, t, a]].

top(T, Reason, [{M, F, As, Info} | _]) -> {Reason =:= T, M, F, As =:= [T], Info}.

%% error/1,2,3: the class, the reason, and the top of the trace, which is the caller's frame: with the arguments
%% error/2,3 are given in place of the arity if they are a list, and the error_info of error/3's options
error_cases() ->
    Info = {error_info, #{cause => #{1 => "why"}, module => ?MODULE}},
    Cases = [{"erlang:error/1", [{atom, [undef]}, {tuple, [{badmatch, [1]}]}, {string, ["text"]}, {big_list, [seq(1, 1000)]}, {map, [#{a => 1.5}]}]},
             {"erlang:error/2", [{args, [badarg, [a, {b}, "c"]]}, {no_args, [badarg, []]}, {none, [badarg, none]}, {big, [seq(1, 1000), [seq(1, 1000)]]},
                                 {improper, [badarg, [a | b]]}, {not_a_list, [badarg, {a}]}]},
             {"erlang:error/3", [{info, [badarg, [a, 1], [Info]]}, {info_none, [badarg, none, [Info]]}, {no_options, [badarg, [a], []]},
                                 {last_info, [badarg, [a], [Info, {error_info, #{cause => last}}]]}, {other_option, [badarg, [a], [Info, {x, 1}]]},
                                 {atom_option, [badarg, [a], [x, Info]]}, {info_no_map, [badarg, [a], [Info, {error_info, 1}]]},
                                 {improper_options, [badarg, [a], [Info | x]]}]}],
    [[begin
          record({N, Label, Form}, fun() -> bif(error, As, Form) end),
          record({N, {trace, Label}, Form}, fun() -> try bif(error, As, Form) catch error:R:Trace -> {top, R =:= hd(As), caller(Form, Trace)} end end)
      end || {Label, As} <- LAs, Form <- [s, t, a]] || {N, LAs} <- Cases],
    %% error_info is the last element of the frame's location (beamrt's frames have no file)
    [record({"erlang:error/3", {location, Form}},
            fun() -> try bif(error, [badarg, [a], [Info]], Form) catch error:_:Trace -> [K || {K, _} <- element(4, hd(Trace)), K =/= file] end end)
     || Form <- [s, t]].

%% (which frame is on top after an apply/3 depends on the build)
caller(a, [{_, _, _, _} | _]) -> frame;
caller(_, [{M, F, As, Info} | _]) -> {M, F, As, [I || {error_info, _} = I <- Info]}.

throw_cases() ->
    bifs("erlang:throw/1", throw, [{atom, [ball]}, {tuple, [{error, badarg}]}, {big_list, [seq(1, 1000)]}, {bits, [<<5:3>>]}, {map, [map(20, #{})]}]).

%% (each character in a tuple: OTP's display writes a list of Latin-1 characters as raw bytes)
atom_to_list_cases() ->
    [record({"erlang:atom_to_list/1", Label, Form}, fun() -> {r, L} = bif(atom_to_list, As, Form), {r, [{C} || C <- L]} end)
     || {Label, As} <- [
          {plain, [hello]}, {empty, ['']}, {quoted, ['Hello world\n']}, {latin1, ['\x{e5}\x{ff}']}, {unicode, ['\x{3b1}\x{4e2d}\x{1f600}']},
          {long, [list_to_atom(lists_dup(255, $x))]}, {long_unicode, [list_to_atom(lists_dup(255, 16#4e2d))]}, {made_at_run_time, [list_to_atom("oracle_" ++ integer_to_list(map_size(map(40, #{}))))]},
          {true, [true]}, {integer, [1]}, {string, ["a"]}, {nil, [[]]}, {pid, [self()]}], Form <- [s, t, a]].
lists_dup(0, _) -> [];
lists_dup(N, X) -> [X | lists_dup(N - 1, X)].

%% every kind of term against every kind, and against an equal one built apart
exact_cases() ->
    Self = self(), Ref = make_ref(), Fun = fun(X) -> {X, Self} end, Big = binary:copy(<<"x">>, 100),
    <<_, Sub:3/binary, _/binary>> = id(<<"xabcx">>), <<_:1, Bits:3/bitstring, _/bitstring>> = id(<<5:5, 0:3>>),
    Make = fun() -> [a, b, 0, 1, -1, 1 bsl 59, 1 bsl 70, -(1 bsl 70), 1.0, 0.0, -0.0, 1.5, [], [1], [1.0], [1 | 2], "abc", {}, {1}, {1.0}, {a, [b]}, <<>>, <<"abc">>, Sub,
                     Bits, <<Big/binary>>, #{}, #{1 => a}, #{1.0 => a}, #{1 => 1.0}, map(40, #{}), maps:put(41, 1, map(40, #{})), Self, Ref, Fun, fun erlang:display/1, seq(1, 1000), deep(2000, x), deep(2000, y)] end,
    [record({N, one_against_all, Form},
            fun() -> {r, [[{I} || {I, Y} <- zip(seq(1, len(Make())), Make()), bif(F, [X, Y], Form) =:= {r, true}] || X <- Make()]} end)
     || {N, F} <- [{"erlang:=:=/2", '=:='}, {"erlang:=/=/2", '=/='}], Form <- [s, t, a]].
zip([], []) -> [];
zip([X | Xs], [Y | Ys]) -> [{X, Y} | zip(Xs, Ys)].

exit_cases() ->
    N = "erlang:exit/1",
    Reasons = [{atom, bye}, {normal, normal}, {kill, kill}, {shutdown, {shutdown, 1}}, {error_like, {badarg, []}}, {list, [1, 2]}],
    [begin
         record({N, {caught, Label}, Form}, fun() -> bif(exit, [T], Form) end),
         record({N, {'after', Label}, Form}, fun() -> S = self(), R = try_(fun() -> try bif(exit, [T], Form) after S ! cleanup end end), {R, flush()} end),
         %% what a monitor and a link of the process see
         record({N, {uncaught, Label}, Form},
                fun() ->
                        process_flag(trap_exit, true),
                        P = spawn_link(fun() -> receive go -> bif(exit, [T], Form) end end),
                        Ref = monitor(process, P),
                        P ! go,
                        Down = receive {'DOWN', Ref, process, P, R1} -> R1 end,
                        Exit = receive {'EXIT', P, R2} -> R2 end,
                        process_flag(trap_exit, false),
                        {down, Down, exit, Exit, alive, is_process_alive(P)}
                end)
     end || {Label, T} <- Reasons, Form <- [s, t, a]].

%% The time itself is not comparable: that it is an integer, does not go back, and is the same clock in
%% every unit (within the calls around it).
monotonic_time_cases() ->
    N = "erlang:monotonic_time/1",
    M = fun(U, Form) -> {r, X} = bif(monotonic_time, [U], Form), X end,
    [record({N, {unit, U}, Form},
            fun() ->
                    A = M(nanosecond, Form), X = M(U, Form), B = M(nanosecond, Form),
                    Lo = erlang:convert_time_unit(A, nanosecond, U), Hi = erlang:convert_time_unit(B, nanosecond, U),
                    {is_integer(X), Lo =< X, X =< Hi, rising(fun() -> M(U, Form) end, X, 1000)}
            end)
     || U <- [second, millisecond, microsecond, nanosecond, native, 1, 10, 1000, 1000000007], Form <- [s, t, a]],
    record({N, advances, all}, fun() -> A = M(millisecond, s), receive after 20 -> ok end, M(millisecond, s) - A >= 20 end),
    bifs(N, monotonic_time, [{bad_atom, [fortnight]}, {zero, [0]}, {negative, [-1]}, {float, [1.0]}, {string, ["second"]}, {neg_big, [-(1 bsl 70)]}]).

rising(_, _, 0) -> true;
rising(F, X, N) -> case F() of Y when Y >= X -> rising(F, Y, N - 1); Y -> {went_back, X, Y} end.

%% `ets:whereis/1` and `ets:safe_fixtable/2`, on a table of this process and of another.
table_cases() ->
    T = ets:new(oracle_table, [named_table]),
    U = ets:new(oracle_table, []),
    S = self(),
    Owner = spawn(fun() -> S ! {private, ets:new(oracle_private, [named_table, private]), ets:new(oracle_protected, [])}, receive stop -> ok end end),
    {Private, Protected} = receive {private, P1, P2} -> {P1, P2} end,
    W = "ets:whereis/1",
    [record({W, {table, N}, Form},
            fun() -> {r, R} = bif(whereis, [N], Form), {r, {is_reference(R), ets:info(R, name), ets:whereis(N) =:= R}} end)
     || N <- [T, Private], Form <- [s, t, a]],
    bifs(W, whereis, [{none, [no_such_table]}, {undefined, [undefined]}, {unnamed, [oracle_protected]}, {integer, [1]}, {string, ["oracle_table"]},
                      {tuple, [{oracle_table}]}]),
    record({W, reference, all}, fun() -> [bif(whereis, [U], Form) || Form <- [s, t, a]] end),
    F = "ets:safe_fixtable/2",
    bifs(F, safe_fixtable, [{named_on, [T, true]}, {named_off, [T, false]}, {unnamed_on, [U, true]}, {unnamed_off, [U, false]}, {off_only, [U, false]},
                            {protected, [Protected, true]}, {private, [Private, true]}, {none, [no_such_table, true]}, {no_table, [1, true]},
                            {no_boolean, [T, 1]}, {other_atom, [T, yes]}]),
    record({F, recorded, all},
           fun() -> R = ets:safe_fixtable(U, true), On = ets:info(U, fixed), ets:safe_fixtable(U, false), {R, On, ets:info(U, fixed)} end),
    %% the table is the same afterwards, and one deleted is none
    ets:insert(U, {a, 1}),
    ets:safe_fixtable(U, true), ets:delete(U, a), ets:safe_fixtable(U, false),
    record({F, contents, all}, fun() -> {ets:lookup(U, a), ets:info(U, size)} end),
    ets:delete(U),
    record({F, deleted, all}, fun() -> ets:safe_fixtable(U, true) end),
    ets:delete(T),
    record({W, deleted, all}, fun() -> ets:whereis(oracle_table) end),
    Owner ! stop.

%% An alias is new every time: what it is and what comes through it, the second message included.
alias_cases() ->
    N = "erlang:alias/1",
    [record({N, {options, L}, Form},
            fun() ->
                    {r, A} = bif(alias, [O], Form),
                    A ! one, A ! two,
                    Got = flush(),
                    {r, {is_reference(A), A =/= erlang:alias(O), Got, unalias(A), unalias(A)}}
            end)
     || {L, O} <- [{none, []}, {explicit, [explicit_unalias]}, {reply, [reply]}, {priority, [priority]}, {both, [reply, priority]},
                   {last_counts, [reply, explicit_unalias]}], Form <- [s, t, a]],
    record({N, others_send, all},
           fun() -> S = self(), A = erlang:alias([]), {P, R} = spawn_monitor(fun() -> A ! {from, other} end), receive {'DOWN', R, process, P, _} -> ok end, {S =:= self(), flush()} end),
    record({N, priority_goes_first, all}, fun() -> A = erlang:alias([priority]), self() ! ordinary, erlang:send(A, urgent, [priority]), flush() end),
    bifs(N, alias, [{unknown, [[foo]]}, {atom, [reply]}, {improper, [[reply | priority]]}, {integer, [1]}, {tuple_option, [[{reply, true}]]}]).

%% As the monotonic time, but that this clock may be set.
system_time_cases() ->
    N = "os:system_time/1",
    [record({N, {unit, U}, Form},
            fun() ->
                    A = os:system_time(nanosecond), {r, X} = bif(system_time, [U], Form), B = os:system_time(nanosecond),
                    Lo = erlang:convert_time_unit(A, nanosecond, U), Hi = erlang:convert_time_unit(B, nanosecond, U),
                    {r, {is_integer(X), Lo =< X, X =< Hi}}
            end)
     || U <- [second, millisecond, microsecond, nanosecond, native, 1, 10, 1000, 1000000007], Form <- [s, t, a]],
    bifs(N, system_time, [{bad_atom, [fortnight]}, {zero, [0]}, {negative, [-1]}, {float, [1.0]}, {string, ["second"]}, {neg_big, [-(1 bsl 70)]}]).

%% The builtins that yield part-way: short arguments; long ones, of which the answer's length, a hash of its elements and
%% its tail are printed; the same while another process sends messages and asks for collections; and a process that
%% is ended by an exit signal in the middle of them.
yielding_cases() ->
    Map = map(40, #{}), Big = 1 bsl 70,
    bifs("erlang:++/2", '++',
         [{two, [[1, 2], [{3}]]}, {left_nil, [[], [1]]}, {right_nil, [[1, a], []]}, {both_nil, [[], []]}, {right_atom, [[1, 2], x]}, {left_nil_right_tuple, [[], {a}]},
          {improper, [[1 | 2], [3]]}, {improper_right_nil, [[1 | 2], []]}, {atom, [a, [1]]}, {atom_right_nil, [a, []]}, {tuple, [{1}, [1]]}]),
    bifs("lists:member/2", list_member,
         [{there, [b, [a, b, c]]}, {not_there, [d, [a, b, c]]}, {nil, [a, []]}, {equal_not_same, [1.0, [1, 2]]}, {big, [Big, [1, 1 bsl 70]]}, {map, [Map, [a, map(40, #{})]]},
          {improper_there, [1, [1 | 2]]}, {improper_not_there, [2, [1 | 2]]}, {atom, [a, a]}, {tuple, [1, {1}]}]),
    bifs("lists:reverse/2", reverse,
         [{two, [[1, 2], [{3}]]}, {nil, [[], [1]]}, {nil_atom, [[], x]}, {to_atom, [[1, 2], x]}, {improper, [[1 | 2], []]}, {atom, [a, []]}, {tuple, [{1}, []]}]),
    Rows = [{a, 1}, x, {}, {b}, {b, 2}, {1, 2.0}],
    bifs("lists:keyfind/3", keyfind,
         [{first, [a, 1, Rows]}, {second_element, [2, 2, Rows]}, {short_tuples, [b, 1, Rows]}, {equal_not_same, [1.0, 1, Rows]}, {not_there, [c, 1, Rows]}, {past_every_tuple, [a, 1 bsl 40, Rows]},
          {nil, [a, 1, []]}, {map, [#{a => 1.0}, 2, [{1, #{a => 1}}, {2, #{a => id(1.0)}}]]}, {zero, [a, 0, Rows]}, {negative, [a, -1, Rows]}, {float, [a, 1.0, Rows]}, {big, [a, Big, Rows]},
          {atom_position, [a, a, Rows]}, {zero_of_nil, [a, 0, []]}, {improper_there, [a, 1, [{a} | b]]}, {improper_not_there, [c, 1, [{a} | b]]}, {atom, [a, 1, a]}]),
    bifs("erlang:length/1", length, [{three, [[a, b, c]]}, {nil, [[]]}, {improper, [[a | b]]}, {atom, [a]}, {tuple, [{1}]}, {map, [Map]}]),
    bifs("erlang:integer_to_list/1", integer_to_list,
         [{I, [I]} || I <- [0, 7, -7, 1 bsl 59 - 1, 1 bsl 59, -(1 bsl 59), -(1 bsl 59) - 1, 1 bsl 64 - 1, 1 bsl 64, -(1 bsl 64), 9999999999999999999, 10000000000000000000, 1 bsl 200]]
         ++ [{zeros, [list_to_integer([$1 | lists_dup(57, $0)])]}, {float, [1.0]}, {atom, [a]}, {string, ["1"]}]),
    L = seq(1, 200000), Improper = improper(200000, x), Keys = with_tail(L, [{k, 7}]), Long = 1 bsl 100000 - 1,
    Cases = [{"erlang:++/2", '++', [{long, [L, [a]]}, {long_atom, [L, x]}, {long_nil, [L, []]}, {long_improper, [Improper, [a]]}, {long_improper_nil, [Improper, []]}]},
             {"lists:member/2", list_member, [{long, [200000, L]}, {long_not_there, [a, L]}, {long_improper, [a, Improper]}]},
             {"lists:reverse/2", reverse, [{long, [L, [a]]}, {long_atom, [L, x]}, {long_improper, [Improper, []]}]},
             {"lists:keyfind/3", keyfind, [{long, [7, 2, Keys]}, {long_not_there, [a, 1, Keys]}, {long_improper, [a, 1, Improper]}]},
             {"erlang:length/1", length, [{long, [L]}, {long_improper, [Improper]}]},
             {"erlang:integer_to_list/1", integer_to_list, [{long, [Long]}, {long_negative, [-Long]}]}],
    long_cases(Cases).

%% The ones that came after them. A map's elements are asked for sorted: their order is not OTP's here.
more_yielding_cases() ->
    Big = 1 bsl 70,
    bifs("erlang:--/2", '--',
         [{two, [[1, 2, 3], [2]]}, {first_of_equals, [[a, b, a, b, a], [a, b, a]]}, {more_on_the_right, [[1], [1, 1, 2]]}, {left_nil, [[], [1]]}, {right_nil, [[1, a], []]}, {both_nil, [[], []]},
          {equal_not_same, [[1, 1.0, 2], [1.0, 2.0]]}, {zeros, [[0.0, -0.0, 0], [-0.0]]}, {big, [[Big, 1], [1 bsl 70]]}, {deep, [[{a, [1]}, #{k => 1}, #{k => 1.0}, <<"b">>], [#{k => id(1)}, <<"b">>, {a, [1]}]]},
          {improper_left, [[1 | 2], [1]]}, {improper_right, [[1], [1 | 2]]}, {improper_left_right_nil, [[1 | 2], []]}, {improper_both, [[1 | 2], [1 | 2]]}, {atom_left, [a, []]}, {atom_right, [[], a]}, {atom_both, [a, b]},
          {tuple, [{1}, [1]]}]),
    Ints = [0, 1, -1, 2, 7, -7, (1 bsl 59) - 1, 1 bsl 59, -(1 bsl 59), -(1 bsl 59) - 1, (1 bsl 63) - 1, 1 bsl 63, -(1 bsl 63), (1 bsl 64) - 1, 1 bsl 64, -(1 bsl 64), (1 bsl 127) - 1, -(1 bsl 128) + 5,
            16#123456789abcdef0123456789abcdef0123456789abcdef, -16#fedcba9876543210fedcba9876543210fedcba9876543210],
    Shifts = [0, 1, -1, 4, 58, 59, 60, 61, 63, 64, 65, -58, -59, -60, -63, -64, -65, 127, 128, -127, -128, 200, -200],
    [[record({N, {by_all, X}, Form}, fun() -> {r, [element(2, bif(F, [X, Y], Form)) || Y <- Shifts]} end) || X <- Ints, Form <- [s, t, a]]
     || {N, F} <- [{"erlang:bsl/2", 'bsl'}, {"erlang:bsr/2", 'bsr'}]],
    [record({"erlang:div/2", {by_all, X}, Form}, fun() -> {r, [element(2, bif('div', [X, Y], Form)) || Y <- Ints, Y =/= 0]} end) || X <- Ints, Form <- [s, t, a]],
    Bad = [{float, [1.0, 1]}, {float_right, [1, 1.0]}, {atom, [a, 1]}, {atom_right, [Big, a]}, {nil, [[], []]}, {binary, [<<1>>, 1]}],
    %% shifts past every integer: by more than the widest has bits, by a shift that is a large integer
    Far = [{far, [1, 1 bsl 40]}, {far_negative, [-1, 1 bsl 40]}, {far_back, [1, -(1 bsl 40)]}, {far_back_negative, [-1, -(1 bsl 40)]}, {big_shift, [1, Big]}, {big_shift_negative, [-1, Big]}, {big_shift_back, [1, -Big]},
           {big_shift_back_negative, [-1, -Big]}, {big_shift_back_of_big, [-Big, -Big]}, {zero_far, [0, 1 bsl 40]}, {zero_far_back, [0, -(1 bsl 40)]}, {zero_big_shift, [0, Big]}, {zero_big_shift_back, [0, -Big]}],
    bifs("erlang:bsl/2", 'bsl', Bad ++ Far),
    bifs("erlang:bsr/2", 'bsr', Bad ++ Far),
    bifs("erlang:div/2", 'div', Bad ++ [{by_zero, [1, 0]}, {zero_by_zero, [0, 0]}, {big_by_zero, [Big, 0]}]),
    %% the widest integers there are (4,194,303 or 4,194,304 bits), one bit less and one more
    [record({"erlang:bsl/2", {widest, L}, Form}, fun() -> {r, R} = bif('bsl', [X, Y], Form), {r, R bsr (4194303 - 8)} end)
     || {L, X, Y} <- [{below, 1, 4194302}, {highest_bit, 1, 4194303}, {past, 1, 4194304}, {below_negative, -1, 4194302}, {lowest, -1, 4194303}, {past_negative, -1, 4194304}, {three, 3, 4194302}, {three_past, 3, 4194303}], Form <- [s, t, a]],
    Few = [0, 1, 17, 32, 33, 1000],
    [record({"maps:merge/2", {sizes, A, B, From}, Form},
            fun() ->
                    M1 = map(A, #{}), M2 = values(From, From + B - 1, #{}),
                    {r, R} = bif(merge, [M1, M2], Form),
                    {r, {map_size(R), R =:= values(From, From + B - 1, M1), [maps:get(K, R, none) || K <- [1, From, A, A + 1, From + B - 1]]}}
            end)
     || A <- Few, B <- Few, From <- [1, A + 1, A div 2 + 1], Form <- [s, t, a], From =/= 1 orelse A > 0, From =/= A div 2 + 1 orelse A > 1],
    Odd = #{1 => a, 1.0 => b, <<"k">> => c, [] => d, {x} => e, Big => f, #{} => g},
    [record({"maps:merge/2", L, Form}, fun() -> {r, R} = bif(merge, [A, B], Form), {r, {map_size(R), [maps:get(K, R, none) || K <- [1, 1.0, <<"k">>, [], {x}, Big, #{}, y]]}} end)
     || {L, A, B} <- [{odd_left, Odd, #{1 => new, y => 1}}, {odd_right, #{1 => new, y => 1}, Odd}, {odd_itself, Odd, Odd}, {zeros, #{0.0 => a, y => 1}, #{-0.0 => b}}], Form <- [s, t, a]],
    bifs("maps:merge/2", merge, [{nothing, [#{}, #{}]}, {left_no_map, [a, #{}]}, {right_no_map, [#{}, a]}, {neither, [[1], {2}]}, {list, [#{1 => 2}, [{1, 2}]]}]),
    Rows = [{a, 1}, x, {}, {b}, {b, 2}, {1, 2.0}],
    bifs("lists:keymember/3", keymember,
         [{first, [a, 1, Rows]}, {second_element, [2, 2, Rows]}, {short_tuples, [b, 1, Rows]}, {equal_not_same, [1.0, 1, Rows]}, {not_there, [c, 1, Rows]}, {past_every_tuple, [a, 1 bsl 40, Rows]},
          {nil, [a, 1, []]}, {map, [#{a => 1.0}, 2, [{1, #{a => 1}}, {2, #{a => id(1.0)}}]]}, {zero, [a, 0, Rows]}, {negative, [a, -1, Rows]}, {float, [a, 1.0, Rows]}, {big, [a, Big, Rows]},
          {atom_position, [a, a, Rows]}, {zero_of_nil, [a, 0, []]}, {improper_there, [a, 1, [{a} | b]]}, {improper_not_there, [c, 1, [{a} | b]]}, {atom, [a, 1, a]}]),
    <<_, Part/binary>> = id(<<"xabc">>), <<_:3, Unaligned:3/binary, _/bits>> = id(<<16#0102030405:40>>),
    bifs("erlang:binary_to_list/1", binary_to_list,
         [{three, [<<1, 0, 255>>]}, {empty, [<<>>]}, {part, [Part]}, {unaligned, [Unaligned]}, {bits, [<<1:9>>]}, {no_byte, [<<1:3>>]}, {list, [[1]]}, {nil, [[]]}, {atom, [a]}, {integer, [1]}]),
    bifs("erlang:list_to_binary/1", list_to_binary,
         [{bytes, [[1, 0, 255]]}, {nil, [[]]}, {nested, [[1, [2, [<<3, 4>>], []], [[]] | <<5>>]]}, {part, [[Part, Unaligned]]}, {binary_tail, [[<<"a">> | <<"b">>]]}, {byte_tail, [[1 | 2]]}, {too_big, [[256]]}, {negative, [[-1]]},
          {float, [[1.0]]}, {big, [[Big]]}, {atom_inside, [[1, a]]}, {tuple_inside, [[{1}]]}, {bits, [[<<1:3>>]]}, {bits_to_a_byte, [[<<1:3>>, <<1:5>>]]}, {bits_tail, [[1 | <<1:3>>]]}, {binary, [<<"a">>]}, {atom, [a]}, {integer, [1]}]),
    N = 200000, L = seq(1, N), Improper = improper(N, x), Keys = with_tail(L, [{k, 7}]), One = id(1), Long = (One bsl 100000) - 1, Wide = (One bsl 2000000) - 1, Half = Wide bsr 1800000, % (not constants: the module would hold them)
    M1 = values(1, 50000, #{}), M2 = values(25001, 75000, #{}), Bytes = [I band 255 || I <- L],
    long_cases([{"erlang:--/2", '--', [{long, [L, seq(N - 20000, N)]}, {long_left, [L, [1]]}, {long_right, [[1, a], L]}, {long_improper, [Improper, [1]]}, {long_improper_right, [[a], Improper]}]},
                {"erlang:bsl/2", 'bsl', [{long, [Wide, 1000001]}, {long_negative, [-Wide, 1000001]}]},
                {"erlang:bsr/2", 'bsr', [{long, [Wide, 1001]}, {long_negative, [-Wide, 1001]}]},
                {"erlang:div/2", 'div', [{long, [Half, Long]}, {long_negative, [-Half, Long]}, {long_by_small, [Wide, 7]}]},
                {"maps:merge/2", merge, [{long, [M1, M2]}, {long_left, [M1, #{1 => 0}]}, {long_right, [#{1 => 0}, M2]}]},
                {"lists:keymember/3", keymember, [{long, [7, 2, Keys]}, {long_not_there, [a, 1, Keys]}, {long_improper, [a, 1, Improper]}]},
                {"erlang:binary_to_list/1", binary_to_list, [{long, [binary:copy(<<"abcdefg">>, 30000)]}]},
                {"erlang:list_to_binary/1", list_to_binary, [{long, [Bytes]}, {long_improper, [improper_bytes(N)]}, {long_bad, [Bytes ++ [256]]}]}]).

%% `rem/2`, `iolist_to_binary/1`, `integer_to_list/2`, `maps:keys/1`, `maps:from_list/1`, `lists:keysearch/3`
text_and_map_cases() ->
    Big = 1 bsl 70,
    Ints = [0, 1, -1, 2, 7, -7, (1 bsl 59) - 1, 1 bsl 59, -(1 bsl 59), -(1 bsl 59) - 1, (1 bsl 63) - 1, 1 bsl 63, -(1 bsl 63), (1 bsl 64) - 1, 1 bsl 64, -(1 bsl 64), (1 bsl 127) - 1, -(1 bsl 128) + 5,
            16#123456789abcdef0123456789abcdef0123456789abcdef, -16#fedcba9876543210fedcba9876543210fedcba9876543210],
    [record({"erlang:rem/2", {by_all, X}, Form}, fun() -> {r, [element(2, bif('rem', [X, Y], Form)) || Y <- Ints, Y =/= 0]} end) || X <- Ints, Form <- [s, t, a]],
    bifs("erlang:rem/2", 'rem', [{float, [1.0, 1]}, {float_right, [1, 1.0]}, {atom, [a, 1]}, {atom_right, [Big, a]}, {nil, [[], []]}, {binary, [<<1>>, 1]}, {by_zero, [1, 0]}, {zero_by_zero, [0, 0]}, {big_by_zero, [Big, 0]}]),
    [record({"erlang:integer_to_list/2", {in_every_base, X}, Form}, fun() -> {r, [element(2, bif(integer_to_list, [X, B], Form)) || B <- seq(2, 36)]} end) || X <- Ints, Form <- [s, t, a]],
    bifs("erlang:integer_to_list/2", integer_to_list, [{L, [X, B]} || {L, X, B} <- [{base_1, 1, 1}, {base_0, 1, 0}, {base_37, 1, 37}, {negative_base, 1, -10}, {big_base, 1, Big}, {float_base, 1, 10.0}, {atom_base, 1, a},
        {big_base_1, Big, 1}, {float, 1.0, 10}, {atom, a, 10}, {both, a, a}, {binary, <<"1">>, 10}]]),
    <<_, Part/binary>> = id(<<"xabc">>), <<_:3, Unaligned:3/binary, _/bits>> = id(<<16#0102030405:40>>),
    bifs("erlang:iolist_to_binary/1", iolist_to_binary,
         [{bytes, [[1, 0, 255]]}, {nil, [[]]}, {nested, [[1, [2, [<<3, 4>>], []], [[]] | <<5>>]]}, {part, [[Part, Unaligned]]}, {binary_tail, [[<<"a">> | <<"b">>]]}, {byte_tail, [[1 | 2]]}, {too_big, [[256]]}, {negative, [[-1]]},
          {float, [[1.0]]}, {big, [[Big]]}, {atom_inside, [[1, a]]}, {tuple_inside, [[{1}]]}, {bits, [[<<1:3>>]]}, {bits_to_a_byte, [[<<1:3>>, <<1:5>>]]}, {bits_tail, [[1 | <<1:3>>]]}, {binary, [<<"a">>]}, {a_part, [Part]},
          {unaligned, [Unaligned]}, {empty, [<<>>]}, {long_binary, [binary:copy(<<"ab">>, 200)]}, {bits_alone, [<<1:3>>]}, {bits_alone_9, [<<1:9>>]}, {atom, [a]}, {integer, [1]}, {map, [#{}]}]),
    %% (the order of the keys is OTP's only for a small map without atoms: OTP29_CONFORMANCE.md)
    bifs("maps:keys/1", keys, [{empty, [#{}]}, {ints, [#{3 => a, 1 => b, 2 => c}]}, {full, [values(1, 32, #{})]}, {one, [#{a => 1}]}, {mixed, [#{<<"k">> => 1, 1 => 2, [] => 3, {x} => 4, 1.0 => 5, Big => 6}]}, {atom, [a]}, {list, [[{1, 2}]]}, {nil, [[]]}, {tuple, [{}]}]),
    [record({"maps:keys/1", {sorted, S}, Form}, fun() -> {r, R} = bif(keys, [map(S, #{})], Form), {r, sort(R)} end) || S <- [31, 32, 33, 34, 100, 1000], Form <- [s, t, a]],
    [record({"maps:keys/1", {twice, S}, Form}, fun() -> M = map(S, #{}), {r, R} = bif(keys, [M], Form), {r, [K || {K, _} <- maps:to_list(M)] =:= R} end) || S <- [5, 33, 1000], Form <- [s, t, a]],
    bifs("maps:from_list/1", from_list, [{L, [As]} || {L, As} <- [{nil, []}, {one, [{a, 1}]}, {last_wins, [{1, a}, {2, b}, {1, c}]}, {equal_not_same, [{1, a}, {1.0, b}]}, {atom, a}, {no_pair, [{1, a}, b]}, {triple, [{1, a, b}]}, {single, [{1}]}, {empty_tuple, [{}]},
        {improper, [{1, a} | b]}, {improper_pair, [{1, a} | {2, b}]}, {map, #{}}, {binary, <<>>}, {list_pair, [[1, 2]]}]]),
    [record({"maps:from_list/1", {pairs, S, Again}, Form},
            fun() ->
                    L = [{I, {I}} || I <- seq(1, S)], {r, R} = bif(from_list, [L ++ [{I, again} || I <- seq(1, Again)]], Form),
                    {r, {map_size(R), R =:= again(Again, map(S, #{})), [maps:get(K, R, none) || K <- [0, 1, Again, Again + 1, S, S + 1]]}}
            end) || S <- [31, 32, 33, 34, 100, 1000], Again <- [0, 1, 20], Form <- [s, t, a]],
    %% (OTP 29.1.2's own from_list/1 may never end for a list with an error when it is short of reductions, seen with 100
    %% pairs and more, so these calls and the long ones start with a whole budget, where it answers)
    [record({"maps:from_list/1", {bad_after, S, Bad}, Form}, fun() -> erlang:yield(), bif(from_list, [with_tail([{I, I} || I <- seq(1, S)], Bad)], Form) end) || S <- [31, 32, 33, 100], Bad <- [[x], x, [{1}], [[1 | 2]]], Form <- [s, t, a]],
    Rows = [{a, 1}, x, {}, {b}, {b, 2}, {1, 2.0}],
    bifs("lists:keysearch/3", keysearch,
         [{first, [a, 1, Rows]}, {second_element, [2, 2, Rows]}, {short_tuples, [b, 1, Rows]}, {equal_not_same, [1.0, 1, Rows]}, {not_there, [c, 1, Rows]}, {past_every_tuple, [a, 1 bsl 40, Rows]},
          {nil, [a, 1, []]}, {map, [#{a => 1.0}, 2, [{1, #{a => 1}}, {2, #{a => id(1.0)}}]]}, {zero, [a, 0, Rows]}, {negative, [a, -1, Rows]}, {float, [a, 1.0, Rows]}, {big, [a, Big, Rows]},
          {atom_position, [a, a, Rows]}, {zero_of_nil, [a, 0, []]}, {improper_there, [a, 1, [{a} | b]]}, {improper_not_there, [c, 1, [{a} | b]]}, {atom, [a, 1, a]}]),
    N = 200000, L = seq(1, N), Improper = improper(N, x), Keys = with_tail(L, [{k, 7}]), One = id(1), Long = (One bsl 100000) - 1, Wide = (One bsl 2000000) - 1, Half = Wide bsr 1800000,
    Bytes = [I band 127 || I <- L], Pairs = [{I, I} || I <- seq(1, 20000)],
    long_cases([{"erlang:rem/2", 'rem', [{long, [-Half, Long - 1]}, {long_by_small, [Wide, 7]}]},
                {"erlang:iolist_to_binary/1", iolist_to_binary, [{long, [Bytes]}, {long_improper, [improper_bytes(N)]}, {long_bad, [Bytes ++ [256]]}, {long_binaries, [[<<"abc">> || _ <- seq(1, 50000)]]}]},
                {"erlang:integer_to_list/2", integer_to_list, [{long, [Long, 7]}, {long_negative, [-Long, 36]}, {long_binary, [Long, 2]}]},
                {"maps:from_list/1", from_list, [{long, [Pairs]}, {long_improper, [with_tail(Pairs, x)]}, {long_bad, [Pairs ++ [x]]}]},
                {"lists:keysearch/3", keysearch, [{long, [7, 2, Keys]}, {long_not_there, [a, 1, Keys]}, {long_improper, [a, 1, Improper]}]}]),
    %% (the keys of a large map: any order, but the same in every form)
    Map = values(1, 50000, #{}),
    [record({"maps:keys/1", long, Form}, fun() -> {r, R} = bif(keys, [Map], Form), {r, {len(R), sum(R, 0), R =:= [K || {K, _} <- maps:to_list(Map)]}} end) || Form <- [s, t, a]].

again(0, M) -> M;
again(N, M) -> again(N - 1, M#{N => again}).
sum([X | L], S) -> sum(L, S + X);
sum([], S) -> S.

improper_bytes(0) -> x;
improper_bytes(N) -> [N band 255 | improper_bytes(N - 1)].
%% `M#{From => From, ..., To => To}`
values(From, To, M) when From > To -> M;
values(From, To, M) -> values(From + 1, To, M#{From => From}).

%% each case printed as a digest, and the first of each builtin again with interference
long_cases(Cases) ->
    [record({N, Label, Form}, fun() -> erlang:yield(), {r, R} = bif(F, As, Form), {r, digest(R)} end) || {N, F, LAs} <- Cases, {Label, As} <- LAs, Form <- [s, t, a]],
    [begin
         record({N, signals_meanwhile, Form},
                fun() -> in_its_own_process(
                    fun() ->
                        S = self(),
                        {P, Ref} = spawn_monitor(fun() -> bother(S, 1) end),
                        {r, R} = bif(F, As, Form),
                        receive {'DOWN', Ref, process, P, normal} -> ok end,
                        {r, digest(R), flush() =:= [{m, I} || I <- seq(1, 100)]}
                    end)
                end),
         [record({N, {ended_meanwhile, Reason}, Form},
                 fun() ->
                         S = self(),
                         {P, Ref} = spawn_monitor(fun() -> S ! {started, self()}, without_end(F, As, Form) end),
                         receive {started, P} -> ok end,
                         exit(P, Reason),
                         receive {'DOWN', Ref, process, P, Why} -> {ended, Why} end
                 end) || Reason <- [kill, bye]]
     end || {N, F, [{long, As} | _]} <- Cases, Form <- [s, t, a]].

digest([{K, V} | _] = L) when is_integer(K), is_integer(V) -> pairs(L);
digest([_ | _] = L) -> digest(L, 0, 0);
digest(M) when is_map(M) -> {map, map_size(M), M =:= without_order(M), pairs(maps:to_list(M))};
digest(B) when is_binary(B), byte_size(B) > 64 -> {bytes, digest(binary_to_list(B), 0, 0)};
digest(I) when is_integer(I), abs(I) >= 1 bsl 256 -> {integer, I < 0, abs(I) rem 1000000007, abs(I) rem ((1 bsl 59) - 55)};
digest(T) -> T.
%% the pairs of a map in any order: OTP's is another one than beamrt's
pairs(L) -> pairs(L, 0, 0).
pairs([{K, V} | L], N, H) -> pairs(L, N + 1, (H + (K * 31 + V) * (K rem 1009 + 1)) rem 1000000007);
pairs([], N, H) -> {pairs, N, hash, H}.
without_order(M) -> maps:from_list(maps:to_list(M)).
digest([X | L], N, H) -> digest(L, N + 1, (H * 31 + case is_integer(X) of true -> X; false -> 7 end) rem 1000000007);
digest(Tail, N, H) -> {elements, N, hash, H, tail, Tail}.

improper(0, Tail) -> Tail;
improper(N, Tail) -> improper(N - 1, [N | Tail]).
with_tail([], Tail) -> Tail;
with_tail([X | L], Tail) -> [X | with_tail(L, Tail)].

%% What `F` answers in a process whose heap holds nothing else: each of the hundred collections copies what is there.
in_its_own_process(F) ->
    {P, Ref} = spawn_monitor(fun() -> exit({answer, F()}) end),
    receive {'DOWN', Ref, process, P, {answer, A}} -> A end.

bother(_, 101) -> [receive {garbage_collect, I, true} -> ok end || I <- seq(1, 100)];
bother(P, I) ->
    P ! {m, I},
    async = erlang:garbage_collect(P, [{async, I}]),
    erlang:yield(),
    bother(P, I + 1).

without_end(F, As, Form) ->
    id(bif(F, As, Form)),
    without_end(F, As, Form).

%% `#{1 => {1}, ..., N => {N}}` over `M`
map(0, M) -> M;
map(N, M) -> map(N - 1, M#{N => {N}}).

%% `maps:remove/2`, over the sizes where the layout changes (32 / 33) and keys that are equal but not the same. The order
%% of a map's keys is not OTP's here, so the result is asked, not printed.
remove_cases() ->
    N = "maps:remove/2",
    Keys = [1, 1.0, 0.0, -0.0, 1 bsl 70, <<"b">>, <<1:3>>, [], {}, "s", {a, 1}, #{}, #{a => 1}, #{a => 1.0}, map(40, #{}), fun erlang:display/1],
    [record({N, {size, Size, What}, Form},
            fun() ->
                    M = map(Size, #{}),
                    {r, R} = bif(remove, [K, M], Form),
                    Back = case M of #{K := V} -> R#{K => V}; _ -> R end,
                    {r, {map_size(R), is_map_key(K, R), Back =:= M, R =:= M, R =:= without(K, Size), erlang:phash2(R) =:= erlang:phash2(without(K, Size))}}
            end)
     || Size <- [0, 1, 2, 31, 32, 33, 34, 35, 64, 100, 1000], {What, K} <- [{first, 1}, {last, Size}, {middle, Size div 2}, {absent, none}, {float, 1.0}],
        Form <- [s, t, a]],
    [record({N, {all_but, I, Rest}, Form},
            fun() ->
                    M = with(Keys, map(Rest, #{})), K = nth(I, Keys),
                    {r, R} = bif(remove, [K, M], Form),
                    {r, {map_size(M) - map_size(R), is_map_key(K, R), [is_map_key(X, R) || X <- Keys], R#{K => key} =:= M}}
            end)
     || Rest <- [0, 50], I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], Form <- [s, t, a]],
    record({N, down_to_nothing, all}, fun() -> drop(100, map(100, #{}), 0) end),
    bifs(N, remove, [{atom, [a, not_a_map]}, {list, [a, [{a, 1}]]}, {integer, [a, 7]}, {tuple, [a, {a, 1}]}]).

without(K, N) -> build(N, K, #{}).
build(0, _, M) -> M;
build(K, K, M) -> build(K - 1, K, M);
build(N, K, M) -> build(N - 1, K, M#{N => {N}}).
with([], M) -> M;
with([K | Ks], M) -> with(Ks, M#{K => key}).
nth(1, [X | _]) -> X;
nth(N, [_ | Xs]) -> nth(N - 1, Xs).
drop(0, M, Wrong) -> {M, Wrong};
drop(N, M, Wrong) ->
    R = maps:remove(N, M),
    drop(N - 1, R, case R =:= map(N - 1, #{}) of true -> Wrong; false -> Wrong + 1 end).

%% The keys of the table cases: equal or not, by the type of the table.
table_keys() -> [k, 1, 1.0, 1 bsl 70, <<"b">>, "s", {k, #{a => 1}}, #{}, #{a => 1}, #{a => 1.0}, #{1 => a}, #{1.0 => a}, map(40, #{}), {map(40, #{}), 1}].

insert_cases() ->
    N = "ets:insert/2",
    [record({N, {Type, Name}, Form},
            fun() ->
                    T = ets:new(oracle_insert, [Type]),
                    R1 = bif(insert, [T, First], Form), R2 = bif(insert, [T, Second], Form),
                    Got = {R1, R2, ets:info(T, size), [length(ets:lookup(T, K)) || K <- table_keys()]},
                    ets:delete(T), Got
            end)
     || Type <- [set, ordered_set, bag, duplicate_bag],
        {Name, First, Second} <- [{again, {k, 1}, {k, 1}}, {other_value, {k, 1}, {k, 2}}, {number, {1, a}, {1.0, a}}, {list, [{K, 1} || K <- table_keys()], [{K, 2} || K <- table_keys()]},
                                  {empty_list, [], []}, {large_map, {map(40, #{}), 1}, {map(40, #{}), 2}}, {map_number, {#{a => 1}, 1}, {#{a => 1.0}, 1}}],
        Form <- [s, t, a]],
    T = ets:new(oracle_insert, [named_table, {keypos, 2}]), S = self(),
    Owner = spawn(fun() -> S ! {tables, ets:new(oracle_private, [private]), ets:new(oracle_protected, []), ets:new(oracle_public, [public])}, receive stop -> ok end end),
    {Private, Protected, Public} = receive {tables, P1, P2, P3} -> {P1, P2, P3} end,
    bifs(N, insert, [{name, [oracle_insert, {v, k}]}, {short, [T, {k}]}, {short_in_list, [T, [{v, new}, {k}]]}, {empty_tuple, [T, {}]}, {atom, [T, k]}, {improper, [T, [{v, k} | x]]},
                     {no_tuple_in_list, [T, [{v, new}, x]]}, {no_table, [no_such_table, {k, 1}]}, {no_table_id, [1, {k, 1}]}, {private, [Private, {k, 1}]}, {protected, [Protected, {k, 1}]},
                     {public, [Public, {k, 1}]}]),
    record({N, nothing_of_a_bad_list, all}, fun() -> {ets:info(T, size), ets:lookup(T, new)} end),
    ets:delete(T), Owner ! stop.

member_cases() ->
    N = "ets:member/2",
    [record({N, {Type, I}, Form},
            fun() ->
                    T = ets:new(oracle_member, [Type]), Key = nth(I, table_keys()),
                    Before = bif(member, [T, Key], Form),
                    ets:insert(T, {Key, 1}),
                    Got = {Before, [bif(member, [T, K], Form) || K <- table_keys()]},
                    ets:delete(T), Got
            end)
     || Type <- [set, ordered_set, bag, duplicate_bag], I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]],
    S = self(),
    Owner = spawn(fun() -> P = ets:new(oracle_private, [private]), Q = ets:new(oracle_protected, []), ets:insert(Q, {k, 1}), S ! {tables, P, Q}, receive stop -> ok end end),
    {Private, Protected} = receive {tables, P1, P2} -> {P1, P2} end,
    bifs(N, member, [{no_table, [no_such_table, k]}, {no_table_id, [1, k]}, {private, [Private, k]}, {protected, [Protected, k]}]),
    Owner ! stop.

put_cases() ->
    N = "persistent_term:put/2",
    [record({N, I, Form},
            fun() ->
                    K = {oracle_put, nth(I, table_keys())},
                    Was = persistent_term:get(K, none),
                    Got = [{bif(put, [K, V], Form), persistent_term:get(K) =:= V} || V <- [1, 1.0, "text", "text", #{a => 1}, map(40, #{}), map(40, #{}), {K, <<0:800>>}, self()]],
                    Others = [persistent_term:get({oracle_put, X}, none) =:= none || X <- table_keys()],
                    persistent_term:erase(K),
                    {r, {Was, Got, Others}}
            end)
     || I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]].

%% What is stored comes back equal, whatever it is, and in a bag in the order it was put in.
lookup_cases() ->
    N = "ets:lookup/2", E = "ets:lookup_element/3", Self = self(), Fun = fun(X) -> {X, Self} end,
    Values = [a, 1.5, -0.0, 1 bsl 70, <<0:800>>, <<5:3>>, "text", {}, map(40, #{}), #{k => [map(3, #{})]}, Fun, fun erlang:display/1, Self, make_ref()],
    [record({N, {Type, I}, Form},
            fun() ->
                    T = ets:new(oracle_lookup, [Type]), Key = nth(I, table_keys()),
                    Rows = [{Key, V, I} || V <- Values],
                    [ets:insert(T, Row) || Row <- Rows],
                    {r, R} = bif(lookup, [T, Key], Form), {r, S} = bif(lookup_element, [T, Key, 2], Form),
                    Want = case Type of bag -> {Rows, Values}; duplicate_bag -> {Rows, Values}; _ -> {[nth(14, Rows)], nth(14, Values)} end,
                    Got = {r, {{R, S} =:= Want, length(R), [length(element(2, bif(lookup, [T, K], Form))) || K <- table_keys()]}},
                    ets:delete(T), Got
            end)
     || Type <- [set, ordered_set, bag, duplicate_bag], I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]],
    [record({E, {value, Type, I}, Form},
            fun() ->
                    T = ets:new(oracle_lookup, [Type]), V = nth(I, Values),
                    ets:insert(T, {k, V}),
                    {r, R} = bif(lookup_element, [T, k, 2], Form), ets:delete(T),
                    {r, case Type of set -> R =:= V; bag -> R =:= [V] end}
            end)
     || Type <- [set, bag], I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]],
    T = ets:new(oracle_lookup, [bag]), ets:insert(T, [{k, 1}, {k, 1, 2}]),
    Owner = spawn(fun() -> P = ets:new(oracle_private, [private]), Q = ets:new(oracle_protected, []), ets:insert(Q, {k, {v}}), Self ! {tables, P, Q}, receive stop -> ok end end),
    {Private, Protected} = receive {tables, P1, P2} -> {P1, P2} end,
    bifs(N, lookup, [{none, [T, x]}, {no_table, [no_such_table, k]}, {no_table_id, [1, k]}, {private, [Private, k]}, {protected, [Protected, k]}]),
    bifs(E, lookup_element, [{key, [T, k, 1]}, {short_row, [T, k, 3]}, {zero, [T, k, 0]}, {negative, [T, k, -1]}, {atom, [T, k, a]}, {float, [T, k, 1.0]}, {large, [T, k, 1 bsl 70]},
                             {none, [T, x, 1]}, {none_bad_position, [T, x, 0]}, {no_table, [no_such_table, k, 1]}, {private, [Private, k, 1]}, {protected, [Protected, k, 2]}]),
    ets:delete(T), Owner ! stop.

%% What is stored comes back equal under its own key alone, and what was got stays as it was when another
%% process replaces it, erases it and stores more, before and after a collection.
get_cases() ->
    N1 = "persistent_term:get/1", N2 = "persistent_term:get/2", Self = self(), Fun = fun(X) -> {X, Self} end,
    Values = [a, 1.5, -0.0, 1 bsl 70, <<0:800>>, <<5:3>>, "text", {}, map(40, #{}), #{k => [map(3, #{})]}, Fun, fun erlang:display/1, Self, make_ref()],
    [record({N1, {key, I}, Form},
            fun() ->
                    K = {oracle_get, nth(I, table_keys())}, V = {I, nth(I, Values)},
                    persistent_term:put(K, V),
                    try
                        %% (get/1 of a key not stored raises: each call has a try of its own)
                        Got = [try bif(get, [{oracle_get, X}], Form) of {r, V} -> same; {r, _} -> other catch error:E -> E end || X <- table_keys()],
                        Default = [case bif(get, [{oracle_get, X}, {no, X}], Form) of {r, V} -> same; {r, {no, X}} -> default; {r, _} -> other end || X <- table_keys()],
                        {r, {Got, Default}}
                    after
                        persistent_term:erase(K)
                    end
            end)
     || I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]],
    [record({N, {borrowed, I}, Form},
            fun() ->
                    V = nth(I, Values), W = {V, [V]}, K = oracle_borrowed,
                    persistent_term:put(K, W),
                    {r, B} = bif(get, case N of N1 -> [K]; N2 -> [K, none] end, Form),
                    {P, M} = spawn_monitor(fun() -> persistent_term:put(K, other), persistent_term:erase(K),
                                                    [persistent_term:put({K, X}, map(40, #{x => X})) || X <- [1, 2, 3]],
                                                    [persistent_term:erase({K, X}) || X <- [1, 2, 3]] end),
                    receive {'DOWN', M, process, P, Why} -> ok end,
                    Before = B =:= W, erlang:garbage_collect(),
                    {r, {Why, Before, B =:= W, bif(get, [K, gone], Form)}}
            end)
     || N <- [N1, N2], I <- [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], Form <- [s, t, a]],
    bifs(N1, get, [{none, [oracle_no_key]}, {none_map, [map(40, #{})]}]),
    bifs(N2, get, [{none, [oracle_no_key, {d, 1}]}, {none_map, [map(40, #{}), map(3, #{})]}]).

%% erlang:whereis/1: its caller's name, another's, one given up, one whose process has ended; what is no name
whereis_cases() ->
    N = "erlang:whereis/1", F = {erlang, whereis}, Self = self(), Where = fun(Name, P, Form) -> {r, P =:= element(2, bif(F, [Name], Form))} end,
    Ended = fun(Name) -> {P, M} = spawn_monitor(fun() -> register(Name, self()) end), receive {'DOWN', M, process, P, normal} -> ok end end,
    [record({N, own, Form}, fun() -> register(oracle_own, Self), try Where(oracle_own, Self, Form) after unregister(oracle_own) end end) || Form <- [s, t, a]],
    [record({N, anothers, Form},
            fun() ->
                    P = spawn(fun() -> receive stop -> ok end end), register(oracle_another, P),
                    try Where(oracle_another, P, Form) after unregister(oracle_another), P ! stop end
            end) || Form <- [s, t, a]],
    [record({N, given_up, Form}, fun() -> register(oracle_own, Self), unregister(oracle_own), bif(F, [oracle_own], Form) end) || Form <- [s, t, a]],
    [record({N, ended, Form}, fun() -> Ended(oracle_ended), bif(F, [oracle_ended], Form) end) || Form <- [s, t, a]],
    bifs(N, F, [{none, [oracle_no_name]}, {undefined, [undefined]}, {empty, ['']}, {integer, [1]}, {string, ["oracle_own"]}, {binary, [<<"oracle_own">>]}, {pid, [Self]}, {tuple, [{oracle_own, node()}]}, {nil, [[]]}]).

%% erlang:get/1: every kind of key finds its own value alone, before and after a collection; one replaced, one erased
dictionary_cases() ->
    N = "erlang:get/1", F = {erlang, get}, Keys = table_keys(), Self = self(), Fun = fun(X) -> {X, Self} end,
    Values = [a, 1.5, 1 bsl 70, <<0:800>>, <<5:3>>, "text", {}, map(40, #{}), #{k => [map(3, #{})]}, Fun, Self, undefined],
    [record({N, keys, Form},
            fun() ->
                    [put({oracle_dict, K}, {I, K}) || {I, K} <- number(Keys, 1)],
                    Get = fun() -> [case bif(F, [{oracle_dict, K}], Form) of {r, {I, K}} -> same; {r, {J, _}} -> J; {r, X} -> X end || {I, K} <- number(Keys, 1)] end,
                    Before = Get(), erlang:garbage_collect(), After = Get(),
                    [erase({oracle_dict, K}) || K <- Keys],
                    {r, {Before, After, Get()}}
            end) || Form <- [s, t, a]],
    [record({N, {value, I}, Form},
            fun() ->
                    put(oracle_dict, V), {r, B} = bif(F, [oracle_dict], Form), put(oracle_dict, other), {r, O} = bif(F, [oracle_dict], Form),
                    erase(oracle_dict), erlang:garbage_collect(), {r, {B =:= V, O, bif(F, [oracle_dict], Form)}}
            end) || {I, V} <- number(Values, 1), Form <- [s, t, a]],
    bifs(N, F, [{none, [oracle_no_key]}, {none_map, [map(40, #{})]}, {nil, [[]]}]).
number([], _) -> [];
number([X | Xs], I) -> [{I, X} | number(Xs, I + 1)].

node_cases() ->
    bifs("erlang:node/0", {erlang, node}, [{none, []}]),
    bifs("erlang:nodes/0", {erlang, nodes}, [{none, []}]),
    %% (a pid, a port and a reference of another node, in the external term format)
    Far = fun(Tag, Rest) -> binary_to_term(<<131, Tag/binary, 119, 8, "far@host", Rest/binary>>) end,
    bifs("erlang:node/1", {erlang, node},
         [{pid, [self()]}, {reference, [make_ref()]}, {far_pid, [Far(<<88>>, <<1:32, 0:32, 7:32>>)]}, {far_port, [Far(<<120>>, <<1:64, 7:32>>)]},
          {far_reference, [Far(<<90, 3:16>>, <<7:32, 1:32, 2:32, 3:32>>)]}, {atom, [node()]}, {integer, [1]}, {'fun', [fun(X) -> X end]}, {tuple, [{self()}]}, {nil, [[]]}]).

%% each operation on every pair of integers around the ends of the small ones and of a word; then what is no integer,
%% and the widest integers there are: the result may be wider yet
bitwise_cases() ->
    Ints = [0, 1, -1, 6, -7, (1 bsl 59) - 1, 1 bsl 59, -(1 bsl 59), -(1 bsl 59) - 1, (1 bsl 63) - 1, 1 bsl 63, -(1 bsl 63), (1 bsl 64) - 1, 1 bsl 64, -(1 bsl 64),
            -(1 bsl 64) - 1, (1 bsl 127) - 1, -(1 bsl 127), 1 bsl 128, -(1 bsl 128) + 5, 16#123456789abcdef0123456789abcdef0123456789abcdef, -16#fedcba9876543210fedcba9876543210fedcba9876543210],
    Half = 1 bsl id(4194239), Widest = Half bor (Half - 1),
    [begin
         [record({N, {all, X}, Form}, fun() -> {r, [element(2, bif(F, [X, Y], Form)) || Y <- Ints]} end) || X <- Ints, Form <- [s, t, a]],
         [record({N, {widest, L}, Form}, fun() -> {r, R} = bif(F, [X, Y], Form), {r, R bsr 4194230} end)
          || {L, X, Y} <- [{itself, Widest, Widest}, {zero, Widest, 0}, {minus_one, Widest, -1}, {negative, -Widest, 1}, {both_negative, -Widest, -Half}], Form <- [s, t, a]],
         bifs(N, F, [{float, [1.0, 1]}, {float_right, [1, 1.0]}, {atom, [a, 1]}, {atom_right, [1 bsl 70, a]}, {nil, [[], []]}, {binary, [<<1>>, 1]}])
     end || {N, F} <- [{"erlang:band/2", {erlang, 'band'}}, {"erlang:bor/2", {erlang, 'bor'}}, {"erlang:bxor/2", {erlang, 'bxor'}}]].

%% erlang:hd/1: a head of every kind, of a proper list, a long one and an improper one, before and after a collection; what
%% is no list with a head
head_cases() ->
    N = "erlang:hd/1", F = {erlang, hd}, Self = self(), Fun = fun(X) -> {X, Self} end,
    Heads = table_keys() ++ [[], [[a]], "text", 1 bsl 200, #{k => [map(3, #{})]}, Fun, Self, undefined, false],
    [record({N, {head, I}, Form},
            fun() ->
                    Ls = [[V], [V, other | table_keys()], [V | improper]],
                    Get = fun() -> [case bif(F, [L], Form) of {r, X} -> X =:= V end || L <- Ls] end,
                    Before = Get(), erlang:garbage_collect(), {r, {Before, Get()}}
            end) || {I, V} <- number(Heads, 1), Form <- [s, t, a]],
    bifs(N, F, [{nil, [[]]}, {atom, [a]}, {integer, [1]}, {wide, [1 bsl 100]}, {float, [1.5]}, {binary, [<<"text">>]}, {bits, [<<5:3>>]}, {tuple, [{a, b}]},
                {map, [#{a => 1}]}, {hashed_map, [map(40, #{})]}, {'fun', [Fun]}, {pid, [Self]}, {reference, [make_ref()]}]).

%% erlang:self/0: the pid its parent was given and the one a message to it goes to, in each process, before and after a
%% collection and a wait
self_cases() ->
    N = "erlang:self/0", F = {erlang, self}, Self = self(),
    [record({N, own, Form}, fun() -> {r, P} = bif(F, [], Form), P ! {oracle_self, Form}, {r, {P =:= Self, receive {oracle_self, Form} -> came end}} end) || Form <- [s, t, a]],
    [record({N, spawned, Form},
            fun() ->
                    {P, M} = spawn_monitor(fun() ->
                                                   {r, A} = bif(F, [], Form), erlang:garbage_collect(), Self ! {oracle_first, A},
                                                   receive go_on -> ok end, {r, B} = bif(F, [], Form), Self ! {oracle_second, B}
                                           end),
                    First = receive {oracle_first, A} -> A =:= P end, P ! go_on, Second = receive {oracle_second, B} -> B =:= P end,
                    receive {'DOWN', M, process, P, normal} -> {r, {First, Second}} end
            end) || Form <- [s, t, a]].
%% ---- of a term alone
term_cases() ->
    Big = 1 bsl 70, Self = self(), <<_, Part/binary>> = id(<<"xabc">>), <<_:3, Unaligned:3/binary, _/bits>> = id(<<16#0102030405:40>>),
    %% (the characters of the name, each in a tuple, as for atom_to_list/1)
    [record({"erlang:list_to_atom/1", L, Form}, fun() -> {r, A} = bif(list_to_atom, [Cs], Form), {r, {is_atom(A), [{C} || C <- atom_to_list(A)]}} end)
     || {L, Cs} <- [{plain, "oracle_atom"}, {there, "hello"}, {empty, ""}, {quoted, "Hello world\n"}, {latin1, [16#e5, 16#ff]}, {unicode, [16#3b1, 16#4e2d, 16#1f600]}, {nul, [0]},
                    {longest, lists_dup(255, $x)}, {longest_unicode, lists_dup(255, 16#4e2d)}, {too_long, lists_dup(256, $x)}, {surrogate, [16#d800]}, {highest, [16#10ffff]}, {past_highest, [16#110000]},
                    {negative, [-1]}, {big, [Big]}, {float, [97.0]}, {nested, ["ab"]}, {of_atoms, [a]}, {improper, [$a | $b]}, {improper_binary, [$a | <<"b">>]}, {binary, <<"abc">>}, {atom, abc}, {integer, 97}], Form <- [s, t, a]],
    record({"erlang:list_to_atom/1", same, all}, fun() -> [element(2, bif(list_to_atom, [id("oracle_") ++ integer_to_list(id(17))], Form)) =:= oracle_17 || Form <- [s, t, a]] end),
    Terms = [a, '', true, undefined, 1, -1, Big, 1.5, [], [a], "abc", {}, {a}, <<>>, <<"abc">>, <<5:3>>, #{}, #{a => 1}, Self, make_ref(), fun(X) -> {X, Self} end, fun erlang:display/1],
    [record({"erlang:is_atom/1", every, Form}, fun() -> {r, [element(2, bif(is_atom, [X], Form)) || X <- Terms]} end) || Form <- [s, t, a]],
    [record({"erlang:byte_size/1", every, Form}, fun() -> {r, [try element(2, bif(byte_size, [X], Form)) catch error:R -> R end || X <- Terms]} end) || Form <- [s, t, a]],
    bifs("erlang:byte_size/1", byte_size, [{part, [Part]}, {unaligned, [Unaligned]}, {bits, [<<1:9>>]}, {long, [<<0:80000>>]}, {long_bits, [<<0:80001>>]}, {atom, [a]}, {list, [[1]]}]),
    Ints = [0, 1, -1, 7, -7, (1 bsl 59) - 1, 1 bsl 59, -(1 bsl 59), -(1 bsl 59) - 1, (1 bsl 63) - 1, 1 bsl 63, -(1 bsl 63), (1 bsl 64) - 1, 1 bsl 64, -(1 bsl 64), (1 bsl 127) - 1, -(1 bsl 128) + 5, 1 bsl 2000],
    Floats = [0.0, -0.0, 1.5, -1.5, 1.0e-10, 0.1, 5.0e-324, 2.2250738585072014e-308, 1.7976931348623157e308, -1.7976931348623157e308, 9007199254740993.0, 123456789.125],
    [record({"erlang:-/1", every, Form}, fun() -> {r, [element(2, bif('-', [X], Form)) || X <- Ints ++ Floats]} end) || Form <- [s, t, a]],
    [record({"erlang:-/2", {by_all, X}, Form}, fun() -> {r, [try element(2, bif('-', [X, Y], Form)) catch error:R -> R end || Y <- Ints ++ Floats ++ [1 bsl 1023, 1 bsl 1025]]} end) || X <- Ints ++ Floats, Form <- [s, t, a]],
    bifs("erlang:-/1", '-', [{atom, [a]}, {nil, [[]]}, {binary, [<<1>>]}, {string, ["1"]}, {tuple, [{1}]}]),
    bifs("erlang:-/2", '-', [{atom, [a, 1]}, {atom_right, [1, a]}, {atom_right_of_float, [1.5, a]}, {atom_right_of_big, [Big, a]}, {nil, [[], []]}, {binary, [<<1>>, 1]}, {lists, [[1], [1]]}, {both, [a, b]}]),
    [record({"erlang:float_to_list/1", {every, X}, Form}, fun() -> bif(float_to_list, [X], Form) end) || X <- Floats, Form <- [s, t, a]],
    bifs("erlang:float_to_list/1", float_to_list, [{integer, [1]}, {big, [Big]}, {atom, [a]}, {string, ["1.0"]}]),
    BI = {erts_internal, binary_to_integer}, NI = "erts_internal:binary_to_integer/2",
    Digits = [<<"0">>, <<"-0">>, <<"+7">>, <<"00012">>, <<"-12">>, <<"1010">>, <<"zZ">>, <<"ff">>, <<"FF">>, <<>>, <<"-">>, <<"+">>, <<"--1">>, <<" 1">>, <<"1 ">>, <<"1_0">>, <<"1.0">>, <<"576460752303423487">>, <<"576460752303423488">>, <<"-576460752303423488">>,
              <<"99999999999999999">>, <<"999999999999999999">>, <<"9999999999999999999">>, <<"123456789012345678901234567890">>, <<"12345678901234567890123456789x">>, <<"000000000000000000000000000000000000000001">>],
    [record({NI, {base, N}, Form}, fun() -> {r, [element(2, bif(BI, [B, N], Form)) || B <- Digits]} end) || N <- [2, 8, 10, 16, 36], Form <- [s, t, a]],
    bifs(NI, BI, [{base_one, [<<"1">>, 1]}, {base_past, [<<"1">>, 37]}, {base_atom, [<<"1">>, a]}, {base_float, [<<"1">>, 10.0]}, {base_big, [<<"1">>, Big]}, {list, ["1", 10]}, {atom, [a, 10]}, {integer, [1, 10]}, {bits, [<<1:9>>, 10]}, {part, [part_of(<<"x123">>), 10]}]).
part_of(B) -> <<_, Part/binary>> = id(B), Part.

%% ---- the keys of a table, one after the other, and taking objects out. The order of a table that is not ordered is no one's: sorted.
key_cases() ->
    S = self(), Big = 1 bsl 70,
    Owner = spawn(fun() -> S ! {tables, [begin T = ets:new(oracle_others, [A]), ets:insert(T, {k, 1}), T end || A <- [private, protected, public]]}, receive stop -> ok end end),
    Others = receive {tables, Ts} -> zip([private, protected, public], Ts) end,
    Types = [set, ordered_set, bag, duplicate_bag],
    Keys = [1, 2.0, 1.5, Big, a, "s", {t, [1]}, #{k => 1}, map(40, #{}), <<0:800>>, [], -7],
    Objects = [{K, V} || K <- Keys, V <- [1, 2]] ++ [{K, 1} || K <- Keys],
    Full = fun(Ty) -> T = ets:new(oracle_keys, [Ty]), ets:insert(T, Objects), T end,
    Walk = fun(Ty, T, Form) -> {r, First} = bif({ets, first}, [T], Form), In = walk(T, First, Form), case Ty of ordered_set -> In; _ -> sort(In) end end,
    _ = [[record({"ets:first/1", {walk, Ty}, Form}, fun() -> T = Full(Ty), W = Walk(Ty, T, Form), ets:delete(T), {r, shown(W)} end),
      record({"ets:first/1", {empty, Ty}, Form}, fun() -> T = ets:new(oracle_empty, [Ty]), R = bif({ets, first}, [T], Form), ets:delete(T), R end),
      record({"ets:next/2", {after_no_key, Ty}, Form},
             fun() -> T = Full(Ty), R = [try element(2, bif({ets, next}, [T, K], Form)) catch error:E -> E end || K <- [none, 0, 1.75, {t}, {t, [1.0]}]], ets:delete(T), R end),
      record({"ets:next/2", {equal_not_same, Ty}, Form}, fun() -> T = ets:new(oracle_one, [Ty]), ets:insert(T, {1, a}), R = [try_(fun() -> bif({ets, next}, [T, K], Form) end) || K <- [1, 1.0]], ets:delete(T), R end),
      record({"ets:delete/2", {each, Ty}, Form},
             fun() -> T = Full(Ty), R = [{element(2, bif({ets, delete}, [T, K], Form)), ets:lookup(T, K), ets:info(T, size)} || K <- Keys ++ [a, none]], ets:delete(T), {r, R} end),
      record({"ets:delete/2", {equal_not_same, Ty}, Form}, fun() -> T = Full(Ty), R = [{bif({ets, delete}, [T, K], Form), ets:info(T, size)} || K <- [1.0, 2]], ets:delete(T), R end),
      record({"ets:delete_object/2", {each, Ty}, Form},
             fun() -> T = Full(Ty), R = [{element(2, bif({ets, delete_object}, [T, O], Form)), [V || {_, V} <- sort(ets:lookup(T, element(1, O)))], ets:info(T, size)} || O <- [{K, V} || K <- Keys, V <- [2, 3, 1]]], ets:delete(T), {r, R} end),
      record({"ets:delete_object/2", {equal_not_same, Ty}, Form},
             fun() -> T = Full(Ty), R = [{bif({ets, delete_object}, [T, O], Form), ets:info(T, size)} || O <- [{1.0, 1}, {1, 1.0}, {2, 2}, {1, 1, 1}, {none}]], ets:delete(T), R end)]
     || Ty <- Types, Form <- [s, t, a]],
    [begin
         bifs("ets:first/1", {ets, first}, [{{others, A}, [T]}]), bifs("ets:next/2", {ets, next}, [{{others, A}, [T, k]}]),
         bifs("ets:delete_object/2", {ets, delete_object}, [{{others, A}, [T, {k, 2}]}]), bifs("ets:delete/2", {ets, delete}, [{{others, A}, [T, k]}])
     end || {A, T} <- Others],
    Gone = ets:new(oracle_gone, [named_table]), ets:delete(Gone), T2 = ets:new(oracle_keypos, [{keypos, 2}]),
    [begin
         bifs("ets:first/1", {ets, first}, [{L, [T]}]), bifs("ets:next/2", {ets, next}, [{L, [T, 1]}]), bifs("ets:delete/2", {ets, delete}, [{L, [T, 1]}]), bifs("ets:delete_object/2", {ets, delete_object}, [{L, [T, {1}]}])
     end || {L, T} <- [{none, no_such_table}, {deleted, Gone}, {integer, 1}, {string, "oracle_keys"}, {reference, make_ref()}]],
    bifs("ets:delete_object/2", {ets, delete_object}, [{no_tuple, [T2, a]}, {too_short, [T2, {1}]}, {long_enough, [T2, {1, 2}]}, {list, [T2, [{1, 2}]]}, {empty_tuple, [T2, {}]}]),
    Owner ! stop.
walk(_, '$end_of_table', _) -> [];
walk(T, K, Form) -> {r, Next} = bif({ets, next}, [T, K], Form), [K | walk(T, Next, Form)].
%% (the pairs of a large map are printed in the order of its hash, which is no one's)
shown(Ks) -> [case K of #{40 := _} -> large_map; _ -> K end || K <- Ks].

table_making_cases() ->
    N = "ets:new/2", F = {ets, new}, Self = self(),
    About = fun(T) -> [case ets:info(T, I) of Self -> self; X -> X end || I <- [name, named_table, type, keypos, protection, size, owner, heir, read_concurrency, write_concurrency, compressed]] end,
    [record({N, L, Form},
            fun() ->
                    {r, T} = bif(F, [oracle_made, Os], Form),
                    R = {is_reference(T) orelse T, About(T), try_(fun() -> ets:insert(T, {a, b}) end), ets:info(T, size)}, ets:delete(T), {r, R}
            end)
     || {L, Os} <- [{none, []}, {named, [named_table]}, {last_type, [bag, ordered_set]}, {last_access, [public, private]}, {twice, [named_table, named_table]}, {second, [{keypos, 2}]}, {third, [{keypos, 3}]}, {last_keypos, [{keypos, 3}, {keypos, 1}]},
                    {no_heir, [{heir, none}]}, {compressed, [compressed]}, {concurrent, [{read_concurrency, true}, {write_concurrency, true}]}, {not_concurrent, [{read_concurrency, false}, {write_concurrency, false}]},
                    {auto, [{write_concurrency, auto}]}, {ordered_concurrent, [ordered_set, {write_concurrency, true}]}, {counters, [{decentralized_counters, true}]}]
         ++ [{O, [O]} || O <- [set, ordered_set, bag, duplicate_bag, public, protected, private]], Form <- [s, t, a]],
    [record({N, new_every_time, Form}, fun() -> {r, A} = bif(F, [oracle_made, []], Form), {r, B} = bif(F, [oracle_made, []], Form), R = A =/= B, ets:delete(A), ets:delete(B), R end) || Form <- [s, t, a]],
    [record({N, name_in_use, Form}, fun() -> T = ets:new(oracle_taken, [named_table]), R = try_(fun() -> bif(F, [oracle_taken, [named_table]], Form) end), {r, U} = bif(F, [oracle_taken, []], Form), ets:delete(T), ets:delete(U), R end) || Form <- [s, t, a]],
    [record({N, dies_with_its_owner, Form},
            fun() -> {P, Ref} = spawn_monitor(fun() -> {r, _} = bif(F, [oracle_short_lived, [named_table, public]], Form) end), receive {'DOWN', Ref, process, P, normal} -> ok end, gone(oracle_short_lived, 100) end) || Form <- [s, t, a]],
    bifs(N, F, [{unknown, [oracle_bad, [foo]]}, {atom, [oracle_bad, set]}, {improper, [oracle_bad, [set | bag]]}, {integer_option, [oracle_bad, [1]]}, {keypos_zero, [oracle_bad, [{keypos, 0}]]}, {keypos_negative, [oracle_bad, [{keypos, -1}]]},
                {keypos_atom, [oracle_bad, [{keypos, a}]]}, {keypos_float, [oracle_bad, [{keypos, 1.0}]]}, {heir_alone, [oracle_bad, [heir]]}, {heir_atom, [oracle_bad, [{heir, a, 1}]]},
                {read_other, [oracle_bad, [{read_concurrency, maybe_so}]]}, {write_other, [oracle_bad, [{write_concurrency, 1}]]}, {triple, [oracle_bad, [{keypos, 1, 1}]]}, {string_name, ["oracle_bad", []]}, {integer_name, [1, []]}, {binary_name, [<<"oracle_bad">>, []]}]).
%% (the table goes while its owner ends, not before)
gone(_, 0) -> still_there;
gone(T, I) -> case ets:whereis(T) of undefined -> gone; _ -> receive after 10 -> gone(T, I - 1) end end.

make_ref_cases() ->
    M = {erlang, make_ref},
    [record({"erlang:make_ref/0", new_every_time, Form}, fun() -> Rs = [element(2, bif(M, [], Form)) || _ <- seq(1, 100)], {r, {[R || R <- Rs, not is_reference(R)], len(sort(Rs)), len([x || R <- Rs, R =:= hd(Rs)]), node(hd(Rs))}} end) || Form <- [s, t, a]].


pure_tuple_map_cases() ->
    M0 = #{a => 1, b => 2},
    T0 = {x, y, z},
    bifs("erlang:element/2", {erlang, element}, [{first, [1, T0]}, {third, [3, T0]}, {zero, [0, T0]}, {past_end, [4, T0]}, {non_tuple, [1, ok]}, {bad_idx, [a, T0]}]),
    bifs("erlang:tuple_size/1", {erlang, tuple_size}, [{ok, [T0]}, {empty, [{}]}, {bad, [ok]}]),
    bifs("erlang:map_size/1", {erlang, map_size}, [{ok, [M0]}, {empty, [#{}]}, {bad, [ok]}]),
    bifs("erlang:map_get/2", {erlang, map_get}, [{hit, [a, M0]}, {miss, [z, M0]}, {bad, [a, ok]}]),
    bifs("erlang:is_map_key/2", {erlang, is_map_key}, [{hit, [a, M0]}, {miss, [z, M0]}, {bad, [a, ok]}]),
    bifs("maps:find/2", {maps, find}, [{hit, [a, M0]}, {miss, [z, M0]}, {bad, [a, ok]}]),
    [record({"maps:put/3", new, Form}, fun() -> {r, M} = bif({maps, put}, [c, 3, M0], Form), {r, sort(maps:to_list(M))} end) || Form <- [s, t, a]],
    [record({"maps:put/3", replace, Form}, fun() -> {r, M} = bif({maps, put}, [a, 9, M0], Form), {r, sort(maps:to_list(M))} end) || Form <- [s, t, a]],
    bifs("maps:put/3", {maps, put}, [{bad, [a, 1, ok]}]),
    bifs("maps:take/2", {maps, take}, [{hit, [a, M0]}, {miss, [z, M0]}, {bad, [a, ok]}]),
    bifs("erlang:>=/2", {erlang, '>='}, [{eq, [2, 2]}, {lt, [1, 2]}, {gt, [3, 2]}, {float_int, [1.0, 1]}]),
    bifs("erlang:max/2", {erlang, max}, [{num, [2, 3]}, {eq, [1, 1.0]}, {eq_rev, [1.0, 1]}]),
    bifs("erlang:min/2", {erlang, min}, [{num, [2, 3]}, {eq, [1, 1.0]}, {eq_rev, [1.0, 1]}]).

batch14_cases() ->
    bifs("erlang:+/2", {erlang, '+'}, [{int, [2, 3]}, {float, [1, 2.5]}, {bad, [a, 1]}]),
    bifs("erlang:*/2", {erlang, '*'}, [{int, [2, 3]}, {float, [2, 1.5]}, {bad, [a, 2]}]),
    bifs("erlang:not/1", {erlang, 'not'}, [{true, [true]}, {false, [false]}, {bad, [1]}]),
    bifs("erlang:split_binary/2", {erlang, split_binary}, [{mid, [<<"abcd">>, 2]}, {zero, [<<"ab">>, 0]}, {past, [<<"ab">>, 5]}, {bad, [ok, 0]}]),
    [record({"ets:match/2", hit, Form}, fun() -> T = ets:new(ow_m14, [set]), true = ets:insert(T, {a, 1}), R = bif({ets, match}, [T, {a, '$1'}], Form), true = ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:match/2", {ets, match}, [{bad, [no_such_table_ow_m14, {a, '$1'}]}]),
    [record({"ets:select/2", hit, Form}, fun() -> T = ets:new(ow_s14, [set]), true = ets:insert(T, {a, 1}), R = bif({ets, select}, [T, [{{a, '$1'}, [], ['$1']}]], Form), true = ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:select/2", {ets, select}, [{bad, [no_such_table_ow_s14, []]}]),
    [record({"ets:take/2", hit, Form}, fun() -> T = ets:new(ow_t14, [set]), true = ets:insert(T, {a, 1}), R = bif({ets, take}, [T, a], Form), true = ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:take/2", {ets, take}, [{bad, [no_such_table_ow_t14, a]}]),
    bifs("erlang:abs/1", {erlang, abs}, [{neg, [-3]}, {flt, [-1.5]}, {bad, [ok]}]),
    [record({"erlang:monotonic_time/0", int, Form}, fun() -> {r, V} = bif({erlang, monotonic_time}, [], Form), {r, is_integer(V)} end) || Form <- [s, t, a]],
    [record({"ets:info/2", size, Form}, fun() -> T = ets:new(ow_i15, [set]), R = bif({ets, info}, [T, size], Form), true = ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:info/2", {ets, info}, [{missing, [no_such_table_ow_i15, size]}]),
    bifs("erlang:tl/1", {erlang, tl}, [{cons, [[1, 2]]}, {empty, [[]]}, {bad, [ok]}]),
    bifs("erlang:bit_size/1", {erlang, bit_size}, [{bin, [<<"ab">>]}, {bits, [<<1:9>>]}, {bad, [ok]}]),
    bifs("erlang:setelement/3", {erlang, setelement}, [{mid, [2, {1, 2, 3}, 9]}, {zero, [0, {1}, 9]}, {bad, [1, ok, 9]}]),
    bifs("maps:is_key/2", {maps, is_key}, [{hit, [a, #{a => 1}]}, {miss, [z, #{a => 1}]}, {bad, [a, []]}]),
    bifs("maps:update/3", {maps, update}, [{hit, [a, 2, #{a => 1}]}, {miss, [z, 2, #{a => 1}]}, {bad, [a, 2, []]}]),
    bifs("erlang:bnot/1", {erlang, 'bnot'}, [{small, [5]}, {neg, [-1]}, {bad, [ok]}]),
    bifs("erlang:and/2", {erlang, 'and'}, [{tt, [true, true]}, {tf, [true, false]}, {bad, [1, true]}]),
    bifs("erlang:or/2", {erlang, 'or'}, [{ff, [false, false]}, {ft, [false, true]}, {bad, [1, false]}]),
    bifs("erlang:xor/2", {erlang, 'xor'}, [{tt, [true, true]}, {tf, [true, false]}, {bad, [1, false]}]),
    bifs("erlang:float/1", {erlang, float}, [{int, [3]}, {flt, [1.5]}, {bad, [ok]}]),
    bifs("erlang:trunc/1", {erlang, trunc}, [{pos, [3.7]}, {neg, [-3.7]}, {int, [5]}, {bad, [ok]}]),
    bifs("erlang:round/1", {erlang, round}, [{pos, [3.7]}, {neg, [-3.7]}, {int, [5]}, {bad, [ok]}]),
    bifs("erlang:ceil/1", {erlang, ceil}, [{pos, [3.2]}, {neg, [-3.2]}, {int, [5]}, {bad, [ok]}]),
    bifs("erlang:floor/1", {erlang, floor}, [{pos, [3.7]}, {neg, [-3.7]}, {int, [5]}, {bad, [ok]}]),
    bifs("erlang:size/1", {erlang, size}, [{tuple, [{a, b}]}, {bin, [<<"abc">>]}, {bad, [ok]}]),
    bifs("erlang:==/2", {erlang, '=='}, [{eq, [1, 1.0]}, {ne, [1, 2]}]),
    bifs("erlang:/=/2", {erlang, '/='}, [{eq, [1, 1.0]}, {ne, [1, 2]}]),
    bifs("erlang:</2", {erlang, '<'}, [{lt, [1, 2]}, {ge, [2, 1]}]),
    bifs("erlang:=</2", {erlang, '=<'}, [{eq, [1, 1.0]}, {gt, [2, 1]}]),
    bifs("erlang:>/2", {erlang, '>'}, [{gt, [2, 1]}, {le, [1, 2]}]),
    bifs("erlang:is_binary/1", {erlang, is_binary}, [{yes, [<<"ab">>]}, {no, [<<1:5>>]}]),
    bifs("erlang:is_bitstring/1", {erlang, is_bitstring}, [{yes, [<<1:5>>]}, {no, [ok]}]),
    bifs("erlang:is_boolean/1", {erlang, is_boolean}, [{yes, [true]}, {no, [ok]}]),
    bifs("erlang:is_float/1", {erlang, is_float}, [{yes, [1.5]}, {no, [1]}]),
    bifs("erlang:is_function/1", {erlang, is_function}, [{yes, [fun erlang:node/0]}, {no, [ok]}]),
    bifs("erlang:is_integer/1", {erlang, is_integer}, [{yes, [42]}, {no, [1.5]}]),
    bifs("erlang:is_list/1", {erlang, is_list}, [{yes, [[1, 2]]}, {no, [ok]}]),
    bifs("erlang:is_map/1", {erlang, is_map}, [{yes, [#{a => 1}]}, {no, [ok]}]),
    bifs("erlang:is_number/1", {erlang, is_number}, [{yes, [1.5]}, {no, [ok]}]),
    bifs("erlang:is_pid/1", {erlang, is_pid}, [{yes, [self()]}, {no, [ok]}]),
    bifs("erlang:is_port/1", {erlang, is_port}, [{no, [ok]}]),
    bifs("erlang:is_reference/1", {erlang, is_reference}, [{yes, [erlang:make_ref()]}, {no, [ok]}]),
    bifs("erlang:is_tuple/1", {erlang, is_tuple}, [{yes, [{a, b}]}, {no, [ok]}]),
    bifs("erlang:is_function/2", {erlang, is_function}, [{yes, [fun erlang:node/0, 0]}, {no, [ok, 1]}, {bad, [ok, -1]}]),
    bifs("erlang:is_record/2", {erlang, is_record}, [{yes, [{r, 1}, r]}, {no, [{s, 1}, r]}, {bad, [{r, 1}, 1]}]),
    bifs("erlang:is_record/3", {erlang, is_record}, [{yes, [{r, 1}, r, 2]}, {no, [{r, 1}, r, 3]}, {bad, [{r, 1}, 1, 2]}]),
    bifs("erlang:is_integer/3", {erlang, is_integer}, [{yes, [5, 1, 10]}, {no, [0, 1, 10]}, {bad, [5, ok, 10]}]),
    bifs("erlang:+/1", {erlang, '+'}, [{int, [7]}, {flt, [1.5]}, {bad, [ok]}]),
    bifs("erlang://2", {erlang, '/'}, [{ok, [6, 2]}, {zero, [1, 0]}, {bad, [ok, 1]}]),
    bifs("erlang:binary_part/3", {erlang, binary_part}, [{ok, [<<"abcd">>, 1, 2]}, {neg, [<<"abcd">>, 3, -2]}, {bad, [<<"abcd">>, 99, 1]}]),
    bifs("erlang:insert_element/3", {erlang, insert_element}, [{ok, [1, {2}, 1]}, {bad, [0, {ok}, 1]}]),
    bifs("erlang:delete_element/2", {erlang, delete_element}, [{ok, [1, {1, 2}]}, {bad, [0, {ok}]}]),
    bifs("maps:get/2", {maps, get}, [{ok, [a, #{a => 1}]}, {miss, [z, #{a => 1}]}, {bad, [a, ok]}]),
    bifs("binary:first/1", {binary, first}, [{ok, [<<"ab">>]}, {empty, [<<>>]}, {bad, [ok]}]),
    bifs("binary:last/1", {binary, last}, [{ok, [<<"ab">>]}, {empty, [<<>>]}, {bad, [ok]}]),
    bifs("binary:at/2", {binary, at}, [{ok, [<<"ab">>, 1]}, {oob, [<<"ab">>, 99]}, {bad, [ok, 0]}]),
    bifs("binary:part/2", {binary, part}, [{ok, [<<"abcd">>, {1, 2}]}, {bad, [<<"abcd">>, {99, 1}]}]),
    bifs("binary:part/3", {binary, part}, [{ok, [<<"abcd">>, 1, 2]}, {neg, [<<"abcd">>, 3, -2]}, {bad, [<<"abcd">>, 99, 1]}]),
    bifs("erts_internal:cmp_term/2", {erts_internal, cmp_term}, [{lt, [1, 2]}, {eq, [1, 1.0]}, {gt, [a, 1]}]),
    bifs("math:sqrt/1", {math, sqrt}, [{ok, [4]}, {neg, [-1]}, {bad, [ok]}]),
    bifs("math:floor/1", {math, floor}, [{pos, [3.7]}, {neg, [-3.7]}, {bad, [ok]}]),
    bifs("math:ceil/1", {math, ceil}, [{pos, [3.2]}, {neg, [-3.2]}, {bad, [ok]}]),
    bifs("math:log/1", {math, log}, [{one, [1]}, {zero, [0]}, {bad, [ok]}]),
    bifs("math:log2/1", {math, log2}, [{ok, [4]}, {zero, [0]}, {bad, [ok]}]),
    bifs("math:log10/1", {math, log10}, [{ok, [100]}, {zero, [0]}, {bad, [ok]}]),
    bifs("math:exp/1", {math, exp}, [{zero, [0]}, {bad, [ok]}]),
    bifs("math:pow/2", {math, pow}, [{ok, [2, 3]}, {bad, [ok, 2]}]),
    bifs("erlang:binary_part/2", {erlang, binary_part}, [{ok, [<<"abcd">>, {1, 2}]}, {bad, [<<"abcd">>, {99, 1}]}]),
    bifs("erlang:float_to_binary/1", {erlang, float_to_binary}, [{ok, [1.5]}, {bad, [ok]}]),
    bifs("erlang:float_to_binary/2", {erlang, float_to_binary}, [{ok, [1.5, [{decimals, 1}]]}, {bad, [ok, []]}]),
    bifs("erlang:float_to_list/2", {erlang, float_to_list}, [{ok, [1.5, [{decimals, 1}]]}, {bad, [ok, []]}]),
    bifs("erlang:binary_to_float/1", {erlang, binary_to_float}, [{ok, [<<"1.5">>]}, {bad, [ok]}]),
    bifs("erlang:list_to_float/1", {erlang, list_to_float}, [{ok, ["1.5"]}, {bad, [ok]}]),
    bifs("erts_internal:time_unit/0", {erts_internal, time_unit}, [{ok, []}]),
    bifs("erts_internal:perf_counter_unit/0", {erts_internal, perf_counter_unit}, [{ok, []}]),
    bifs("erlang:integer_to_binary/1", {erlang, integer_to_binary}, [{pos, [42]}, {neg, [-7]}, {bad, [ok]}]),
    bifs("erlang:integer_to_binary/2", {erlang, integer_to_binary}, [{hex, [255, 16]}, {bad_base, [255, 1]}]),
    bifs("erlang:atom_to_binary/2", {erlang, atom_to_binary}, [{utf8, [ok, utf8]}, {latin1, [ok, latin1]}, {bad, [1, utf8]}]),
    bifs("binary:encode_unsigned/1", {binary, encode_unsigned}, [{ok, [258]}, {zero, [0]}, {bad, [-1]}]),
    bifs("binary:encode_unsigned/2", {binary, encode_unsigned}, [{big, [258, big]}, {little, [258, little]}, {bad, [258, ok]}]),
    bifs("binary:decode_unsigned/1", {binary, decode_unsigned}, [{ok, [<<1, 2>>]}, {empty, [<<>>]}, {bad, [ok]}]),
    bifs("binary:decode_unsigned/2", {binary, decode_unsigned}, [{big, [<<1, 2>>, big]}, {little, [<<2, 1>>, little]}, {bad, [ok, little]}]),
    bifs("binary:referenced_byte_size/1", {binary, referenced_byte_size}, [{ok, [<<"abcd">>]}, {bad, [ok]}]),
    bifs("unicode:bin_is_7bit/1", {unicode, bin_is_7bit}, [{ascii, [<<"abc">>]}, {nonascii, [<<200>>]}, {nonbin, [ok]}]),
    bifs("erlang:binary_to_atom/2", {erlang, binary_to_atom}, [{utf8, [<<"ok">>, utf8]}, {latin1, [<<"ok">>, latin1]}, {bad, [ok, utf8]}]),
    bifs("erlang:binary_to_existing_atom/2", {erlang, binary_to_existing_atom}, [{utf8, [<<"ok">>, utf8]}, {bad, [ok, utf8]}]),
    bifs("erlang:list_to_existing_atom/1", {erlang, list_to_existing_atom}, [{ok, ["ok"]}, {bad, [ok]}]),
    [record({"erlang:system_time/0", ok, Form}, fun() -> A = erlang:system_time(), {r, X} = bif({erlang, system_time}, [], Form), B = erlang:system_time(), {r, is_integer(X) andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    [record({"erlang:system_time/1", second, Form}, fun() -> A = erlang:system_time(second), {r, X} = bif({erlang, system_time}, [second], Form), B = erlang:system_time(second), {r, is_integer(X) andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    bifs("erlang:system_time/1", {erlang, system_time}, [{bad, [not_a_unit]}]),
    [record({"os:system_time/0", ok, Form}, fun() -> A = os:system_time(), {r, X} = bif({os, system_time}, [], Form), B = os:system_time(), {r, is_integer(X) andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    [record({"erlang:timestamp/0", ok, Form}, fun() -> A = erlang:timestamp(), {r, X} = bif({erlang, timestamp}, [], Form), B = erlang:timestamp(), {r, is_tuple(X) andalso tuple_size(X) =:= 3 andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    [record({"erlang:time_offset/0", ok, Form}, fun() -> {r, X} = bif({erlang, time_offset}, [], Form), {r, is_integer(X)} end) || Form <- [s, t, a]],
    [record({"erlang:time_offset/1", second, Form}, fun() -> {r, X} = bif({erlang, time_offset}, [second], Form), {r, is_integer(X)} end) || Form <- [s, t, a]],
    bifs("erlang:time_offset/1", {erlang, time_offset}, [{bad, [not_a_unit]}]),
    [record({"os:timestamp/0", ok, Form}, fun() -> A = os:timestamp(), {r, X} = bif({os, timestamp}, [], Form), B = os:timestamp(), {r, is_tuple(X) andalso tuple_size(X) =:= 3 andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    [record({"os:perf_counter/0", ok, Form}, fun() -> A = os:perf_counter(), {r, X} = bif({os, perf_counter}, [], Form), B = os:perf_counter(), {r, is_integer(X) andalso A =< X andalso X =< B} end) || Form <- [s, t, a]],
    bifs("erlang:iolist_size/1", {erlang, iolist_size}, [{ok, [[<<"ab">>, 99]]}, {empty, [[]]}, {bad, [ok]}]),
    bifs("erlang:iolist_to_iovec/1", {erlang, iolist_to_iovec}, [{ok, [[<<"ab">>, 99]]}, {empty, [[]]}, {bad, [ok]}]),
    bifs("binary:list_to_bin/1", {binary, list_to_bin}, [{ok, [[<<"ab">>, 99]]}, {empty, [[]]}, {bad, [ok]}]),
    bifs("erlang:binary_to_list/3", {erlang, binary_to_list}, [{ok, [<<"abcd">>, 2, 3]}, {bad, [<<"abcd">>, 3, 2]}]),
    bifs("erlang:bitstring_to_list/1", {erlang, bitstring_to_list}, [{bytes, [<<1, 2>>]}, {bits, [<<1, 2, 3:4>>]}, {bad, [ok]}]),
    bifs("maps:values/1", {maps, values}, [{ok, [#{a => 1}]}, {empty, [#{}]}, {bad, [ok]}]),
    bifs("erlang:md5/1", {erlang, md5}, [{ok, [<<"abc">>]}, {bad, [ok]}]),
    bifs("erlang:crc32/1", {erlang, crc32}, [{ok, [<<"abc">>]}, {bad, [ok]}]),
    bifs("erlang:crc32/2", {erlang, crc32}, [{ok, [0, <<"abc">>]}, {bad, [ok, <<"abc">>]}]),
    bifs("erlang:adler32/1", {erlang, adler32}, [{ok, [<<"abc">>]}, {bad, [ok]}]),
    bifs("erlang:adler32/2", {erlang, adler32}, [{ok, [1, <<"abc">>]}, {bad, [ok, <<"abc">>]}]),
    bifs("erlang:tuple_to_list/1", {erlang, tuple_to_list}, [{ok, [{1, 2}]}, {empty, [{}]}, {bad, [ok]}]),
    [record({"erlang:unique_integer/0", ok, Form}, fun() -> {r, X} = bif({erlang, unique_integer}, [], Form), {r, is_integer(X)} end) || Form <- [s, t, a]],
    bifs("erlang:get/0", {erlang, get}, [{empty, []}]),
    bifs("ets:is_compiled_ms/1", {ets, is_compiled_ms}, [{not_ms, [ok]}]),
    bifs("maps:from_keys/2", {maps, from_keys}, [{ok, [[a, b], 1]}, {empty, [[], 1]}, {bad, [ok, 1]}]),
    bifs("erlang:make_tuple/2", {erlang, make_tuple}, [{ok, [2, ok]}, {empty, [0, ok]}, {bad, [ok, ok]}]),
    bifs("erlang:make_tuple/3", {erlang, make_tuple}, [{ok, [3, ok, [{2, 9}]]}, {bad, [3, ok, ok]}]),
    bifs("binary:copy/1", {binary, copy}, [{ok, [<<"ab">>]}, {bad, [ok]}]),
    bifs("binary:copy/2", {binary, copy}, [{ok, [<<"ab">>, 3]}, {zero, [<<"ab">>, 0]}, {bad, [ok, 3]}]),
    bifs("erlang:phash2/1", {erlang, phash2}, [{int, [1]}, {atom, [ok]}]),
    bifs("erlang:phash2/2", {erlang, phash2}, [{ok, [1, 100]}, {bad, [1, ok]}]),
    bifs("erlang:phash/2", {erlang, phash}, [{ok, [1, 100]}, {bad, [1, ok]}]),
    bifs("erlang:external_size/1", {erlang, external_size}, [{ok, [ok]}]),
    bifs("erlang:external_size/2", {erlang, external_size}, [{ok, [ok, []]}, {bad, [ok, ok]}]),
    bifs("ets:info/1", {ets, info}, [{missing, [no_such_table_ow_i1]}, {bad, [1]}]),
    [record({"ets:last/1", ok, Form}, fun() -> T = ets:new(ow_la, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, last}, [T], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:last/1", {ets, last}, [{bad, [no_such_table_ow_la]}]),
    [record({"ets:prev/2", ok, Form}, fun() -> T = ets:new(ow_pr, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, prev}, [T, 2], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:prev/2", {ets, prev}, [{bad, [no_such_table_ow_pr, 1]}]),
    [record({"ets:first_lookup/1", ok, Form}, fun() -> T = ets:new(ow_fl, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, first_lookup}, [T], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:first_lookup/1", {ets, first_lookup}, [{bad, [no_such_table_ow_fl]}]),
    [record({"ets:last_lookup/1", ok, Form}, fun() -> T = ets:new(ow_ll, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, last_lookup}, [T], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:last_lookup/1", {ets, last_lookup}, [{bad, [no_such_table_ow_ll]}]),
    [record({"ets:next_lookup/2", ok, Form}, fun() -> T = ets:new(ow_nl, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, next_lookup}, [T, 1], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:next_lookup/2", {ets, next_lookup}, [{bad, [no_such_table_ow_nl, 1]}]),
    [record({"ets:prev_lookup/2", ok, Form}, fun() -> T = ets:new(ow_pl, [ordered_set]), true = ets:insert(T, [{1, a}, {2, b}]), R = bif({ets, prev_lookup}, [T, 2], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:prev_lookup/2", {ets, prev_lookup}, [{bad, [no_such_table_ow_pl, 1]}]),
    [record({"ets:rename/2", ok, Form}, fun() -> T = ets:new(ow_rn, [named_table]), R = bif({ets, rename}, [T, ow_rn2], Form), ets:delete(ow_rn2), R end) || Form <- [s, t, a]],
    bifs("ets:rename/2", {ets, rename}, [{bad, [no_such_table_ow_rn, ow_rn2]}]),
    [record({"ets:setopts/2", ok, Form}, fun() -> T = ets:new(ow_so, [set]), R = bif({ets, setopts}, [T, {heir, none}], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:setopts/2", {ets, setopts}, [{bad, [no_such_table_ow_so, {heir, none}]}]),
    [record({"atomics:get/2", ok, Form}, fun() -> A = atomics:new(2, []), bif({atomics, get}, [A, 1], Form) end) || Form <- [s, t, a]],
    bifs("atomics:get/2", {atomics, get}, [{bad, [ok, 1]}]),
    [record({"atomics:put/3", ok, Form}, fun() -> A = atomics:new(2, []), bif({atomics, put}, [A, 1, 7], Form) end) || Form <- [s, t, a]],
    bifs("atomics:put/3", {atomics, put}, [{bad, [ok, 1, 7]}]),
    [record({"atomics:add/3", ok, Form}, fun() -> A = atomics:new(2, []), bif({atomics, add}, [A, 1, 3], Form) end) || Form <- [s, t, a]],
    bifs("atomics:add/3", {atomics, add}, [{bad, [ok, 1, 3]}]),
    [record({"atomics:add_get/3", ok, Form}, fun() -> A = atomics:new(2, []), bif({atomics, add_get}, [A, 1, 3], Form) end) || Form <- [s, t, a]],
    bifs("atomics:add_get/3", {atomics, add_get}, [{bad, [ok, 1, 3]}]),
    [record({"atomics:exchange/3", ok, Form}, fun() -> A = atomics:new(2, []), bif({atomics, exchange}, [A, 1, 9], Form) end) || Form <- [s, t, a]],
    bifs("atomics:exchange/3", {atomics, exchange}, [{bad, [ok, 1, 9]}]),
    [record({"erts_internal:counters_get/2", ok, Form}, fun() -> C = case counters:new(2, [write_concurrency]) of {write_concurrency, Ref} -> Ref; Ref -> Ref end, bif({erts_internal, counters_get}, [C, 1], Form) end) || Form <- [s, t, a]],
    bifs("erts_internal:counters_get/2", {erts_internal, counters_get}, [{bad, [ok, 1]}]),
    [record({"erts_internal:counters_put/3", ok, Form}, fun() -> C = case counters:new(2, [write_concurrency]) of {write_concurrency, Ref} -> Ref; Ref -> Ref end, bif({erts_internal, counters_put}, [C, 1, 5], Form) end) || Form <- [s, t, a]],
    bifs("erts_internal:counters_put/3", {erts_internal, counters_put}, [{bad, [ok, 1, 5]}]),
    [record({"ets:insert_new/2", ok, Form}, fun() -> T = ets:new(ow_in, [set]), R = bif({ets, insert_new}, [T, {1, a}], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:insert_new/2", {ets, insert_new}, [{bad, [no_such_table_ow_in, {1, a}]}]),
    [record({"ets:update_counter/3", ok, Form}, fun() -> T = ets:new(ow_uc, [set]), true = ets:insert(T, {1, 0}), R = bif({ets, update_counter}, [T, 1, 2], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:update_counter/3", {ets, update_counter}, [{bad, [no_such_table_ow_uc, 1, 2]}]),
    [record({"ets:update_element/3", ok, Form}, fun() -> T = ets:new(ow_ue, [set]), true = ets:insert(T, {1, a}), R = bif({ets, update_element}, [T, 1, {2, b}], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:update_element/3", {ets, update_element}, [{bad, [no_such_table_ow_ue, 1, {2, b}]}]),
    [record({"ets:slot/2", ok, Form}, fun() -> T = ets:new(ow_sl, [ordered_set]), R = bif({ets, slot}, [T, 0], Form), ets:delete(T), R end) || Form <- [s, t, a]],
    bifs("ets:slot/2", {ets, slot}, [{bad, [no_such_table_ow_sl, 0]}]),
    [record({"ets:match_spec_compile/1", ok, Form}, fun() -> R = bif({ets, match_spec_compile}, [[{'_', [], [true]}]], Form), case R of {r, V} -> {r, is_reference(V) orelse V}; _ -> R end end) || Form <- [s, t, a]],
    bifs("ets:match_spec_compile/1", {ets, match_spec_compile}, [{bad, [ok]}]),
    [record({"erts_internal:counters_add/3", ok, Form}, fun() -> C = case counters:new(2, [write_concurrency]) of {write_concurrency, Ref} -> Ref; Ref -> Ref end, bif({erts_internal, counters_add}, [C, 1, 2], Form) end) || Form <- [s, t, a]],
    bifs("erts_internal:counters_add/3", {erts_internal, counters_add}, [{bad, [ok, 1, 2]}]),
    [record({"erts_internal:map_next/3", ok, Form}, fun() -> bif({erts_internal, map_next}, [0, #{}, iterator], Form) end) || Form <- [s, t, a]],
    bifs("erts_internal:map_next/3", {erts_internal, map_next}, [{bad, [0, ok, iterator]}]),
    [record({"erlang:unique_integer/1", ok, Form}, fun() -> R = bif({erlang, unique_integer}, [[]], Form), case R of {r, V} -> {r, is_integer(V) orelse V}; _ -> R end end) || Form <- [s, t, a]],
    bifs("erlang:unique_integer/1", {erlang, unique_integer}, [{bad, [ok]}]),
    bifs("erlang:append_element/2", {erlang, append_element}, [{ok, [{1}, 2]}, {bad, [ok, 2]}]),
    bifs("erlang:decode_packet/3", {erlang, decode_packet}, [{ok, [raw, <<"abc">>, []]}, {bad, [raw, ok, []]}]),
    bifs("binary:split/2", {binary, split}, [{ok, [<<"a,b,a">>, <<",">>]}, {bad, [ok, <<",">>]}]),
    bifs("binary:split/3", {binary, split}, [{ok, [<<"a,b,a">>, <<",">>, [global]]}, {bad, [<<"a,b">>, <<",">>, ok]}]),
    bifs("binary:match/2", {binary, match}, [{ok, [<<"a,b,a">>, <<",">>]}, {bad, [ok, <<",">>]}]),
    bifs("binary:match/3", {binary, match}, [{ok, [<<"a,b,a">>, <<",">>, []]}, {bad, [<<"a,b">>, <<",">>, ok]}]),
    bifs("binary:matches/2", {binary, matches}, [{ok, [<<"a,b,a">>, <<",">>]}, {bad, [ok, <<",">>]}]),
    bifs("binary:matches/3", {binary, matches}, [{ok, [<<"a,b,a">>, <<",">>, []]}, {bad, [<<"a,b">>, <<",">>, ok]}]),
    [record({"binary:compile_pattern/1", ok, Form}, fun() -> R = bif({binary, compile_pattern}, [<<"a">>], Form), case R of {r, {bm, V}} -> {r, is_reference(V)}; _ -> R end end) || Form <- [s, t, a]],
    bifs("binary:compile_pattern/1", {binary, compile_pattern}, [{bad, [123]}]),
    bifs("ets:match_spec_run_r/3", {ets, match_spec_run_r}, [{ok, [[], ets:match_spec_compile([{'$1', [], ['$1']}]), [0]]}, {bad, [123, ok, []]}]),
    bifs("erlang:term_to_binary/1", {erlang, term_to_binary}, [{ok, [ok]}]),
    bifs("erlang:term_to_binary/2", {erlang, term_to_binary}, [{ok, [ok, [deterministic]]}, {bad, [ok, [bad]]}]),
    bifs("erlang:term_to_iovec/1", {erlang, term_to_iovec}, [{ok, [ok]}]),
    bifs("erlang:term_to_iovec/2", {erlang, term_to_iovec}, [{ok, [ok, [deterministic]]}, {bad, [ok, [bad]]}]),
    bifs("erlang:system_info/1", {erlang, system_info}, [{wordsize, [wordsize]}, {bad, [123]}]),
    bifs("os:getenv/1", {os, getenv}, [{missing, ["__BEAMC_NO_SUCH_ENV_VAR__"]}, {bad, [123]}]),
    bifs("erlang:module_loaded/1", {erlang, module_loaded}, [{erlang, [erlang]}, {missing, [no_such_beamc_mod]}, {bad, [123]}]),
    bifs("file:native_name_encoding/0", {file, native_name_encoding}, [{ok, []}]),
    [record({"erlang:registered/0", ok, Form}, fun() -> case bif({erlang, registered}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    [record({"erlang:processes/0", ok, Form}, fun() -> case bif({erlang, processes}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    [record({"erlang:ports/0", ok, Form}, fun() -> case bif({erlang, ports}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    bifs("erlang:has_prepared_code_on_load/1", {erlang, has_prepared_code_on_load}, [{erlang, [erlang]}, {bad, [123]}]),
    bifs("erlang:display_string/2", {erlang, display_string}, [{empty, [stdout, ""]}, {bad, [123, ok]}]),
    bifs("erlang:list_to_tuple/1", {erlang, list_to_tuple}, [{ok, [[1, 2]]}, {bad, [ok]}]),
    bifs("unicode:characters_to_list/2", {unicode, characters_to_list}, [{ok, [<<"hi">>, utf8]}, {bad, [ok, utf8]}]),
    bifs("erlang:function_exported/3", {erlang, function_exported}, [{ok, [erlang, length, 1]}, {bad, [123, length, 1]}]),
    bifs("unicode:characters_to_binary/2", {unicode, characters_to_binary}, [{ok, ["hi", utf8]}, {bad, [ok, utf8]}]),
    [record({"erlang:pid_to_list/1", ok, Form}, fun() -> case bif({erlang, pid_to_list}, [self()], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    bifs("erlang:pid_to_list/1", {erlang, pid_to_list}, [{bad, [ok]}]),
    [record({"erlang:port_to_list/1", ok, Form}, fun() -> case erlang:ports() of [P | _] -> case bif({erlang, port_to_list}, [P], Form) of {r, L} -> {r, is_list(L)}; R -> R end; [] -> {r, true} end end) || Form <- [s, t, a]],
    bifs("erlang:port_to_list/1", {erlang, port_to_list}, [{bad, [ok]}]),
    bifs("erlang:is_builtin/3", {erlang, is_builtin}, [{ok, [erlang, length, 1]}, {bad, [123, length, 1]}]),
    [record({"erlang:md5_update/2", ok, Form}, fun() -> case bif({erlang, md5_update}, [erlang:md5_init(), <<"a">>], Form) of {r, B} -> {r, is_binary(B)}; R -> R end end) || Form <- [s, t, a]],
    bifs("erlang:md5_update/2", {erlang, md5_update}, [{bad, [ok, <<"a">>]}]),
    bifs("erlang:nodes/1", {erlang, nodes}, [{visible, [visible]}, {bad, [123]}]),
    bifs("erts_internal:list_to_integer/2", {erts_internal, list_to_integer}, [{ok, ["42", 10]}, {bad, [ok, 10]}]),
    [record({"erlang:loaded/0", ok, Form}, fun() -> case bif({erlang, loaded}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    [record({"erlang:md5_final/1", ok, Form}, fun() -> bif({erlang, md5_final}, [erlang:md5_update(erlang:md5_init(), <<"a">>)], Form) end) || Form <- [s, t, a]],
    bifs("erlang:md5_final/1", {erlang, md5_final}, [{bad, [ok]}]),
    [record({"erlang:md5_init/0", ok, Form}, fun() -> case bif({erlang, md5_init}, [], Form) of {r, B} -> {r, is_binary(B)}; R -> R end end) || Form <- [s, t, a]],
    bifs("erlang:nodes/2", {erlang, nodes}, [{visible, [visible, #{}]}, {bad, [123, ok]}]),
    [record({"erlang:pre_loaded/0", ok, Form}, fun() -> case bif({erlang, pre_loaded}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    [record({"erlang:ref_to_list/1", ok, Form}, fun() -> case bif({erlang, ref_to_list}, [make_ref()], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    bifs("erlang:ref_to_list/1", {erlang, ref_to_list}, [{bad, [ok]}]),
    [record({"os:getpid/0", ok, Form}, fun() -> case bif({os, getpid}, [], Form) of {r, L} -> {r, is_list(L)}; R -> R end end) || Form <- [s, t, a]],
    [record({"net_kernel:dflag_unicode_io/1", ok, Form}, fun() -> bif({net_kernel, dflag_unicode_io}, [self()], Form) end) || Form <- [s, t, a]],
    bifs("io:printable_range/0", {io, printable_range}, [{ok, []}]),
    bifs("error_logger:warning_map/0", {error_logger, warning_map}, [{ok, []}]),
    bifs("string:list_to_float/1", {string, list_to_float}, [{ok, ["1.5"]}, {bad, [ok]}]),
    bifs("re:run/3", {re, run}, [{hit, [<<"abc">>, <<"b">>, []]}, {miss, [<<"abc">>, <<"z">>, []]}, {bad, [<<"abc">>, 123, []]}]),
    bifs("re:run/2", {re, run}, [{hit, [<<"abc">>, <<"b">>]}, {miss, [<<"abc">>, <<"z">>]}, {bad, [<<"abc">>, 123]}]),
    bifs("erlang:cancel_timer/1", {erlang, cancel_timer}, [{miss, [make_ref()]}, {bad, [ok]}]),
    bifs("erlang:read_timer/1", {erlang, read_timer}, [{miss, [make_ref()]}, {bad, [ok]}]),
    bifs("erlang:fun_info/2", {erlang, fun_info}, [{arity, [fun erlang:self/0, arity]}, {mod, [fun erlang:self/0, module]}, {bad, [ok, arity]}]),
    bifs("erlang:fun_info_mfa/1", {erlang, fun_info_mfa}, [{ok, [fun erlang:self/0]}, {bad, [ok]}]).

%% ---- send

send(D, M, s) -> R = (D ! M), {r, R};
send(D, M, t) -> {r, send_tail(D, M)};
send(D, M, a) -> {r, apply(id(erlang), id(send), [D, M])}.
send_tail(D, M) -> D ! M.

sends(Label, F) -> [record({send, Label, Form}, fun() -> F(Form) end) || Form <- [s, t, a]].

send_cases() ->
    S = self(),
    Dead = dead(),
    Remote = binary_to_term(<<131, 88, 119, 3, "a@b", 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1>>),
    sends(self, fun(X) -> {send(S, {m, X}, X), flush()} end),
    sends(other, fun(X) -> P = collector(), {send(P, {m, X}, X), collected(P)} end),
    sends(dead, fun(X) -> {send(Dead, m, X), flush()} end),
    sends(remote_pid, fun(X) -> {send(Remote, m, X), flush()} end),
    sends(registered_self, fun(X) -> register(oracle_name, S), R = send(oracle_name, m, X), unregister(oracle_name), {R, flush()} end),
    sends(registered_other, fun(X) -> P = collector(), register(oracle_name, P), R = send(oracle_name, m, X), {R, collected(P)} end),
    sends(unregistered, fun(X) -> send(no_such_name, m, X) end),
    sends(name_at_node, fun(X) -> P = collector(), register(oracle_name, P), R = send({oracle_name, node()}, m, X), {R, collected(P)} end),
    sends(unregistered_at_node, fun(X) -> {send({no_such_name, node()}, m, X), flush()} end),
    sends(name_at_other_node, fun(X) -> {send({no_such_name, 'a@b'}, m, X), flush()} end),
    [sends({bad, L}, fun(X) -> send(D, m, X) end)
     || {L, D} <- [{integer, 1}, {float, 1.5}, {nil, []}, {string, "name"}, {binary, <<"name">>}, {map, #{}}, {tuple1, {a}}, {tuple3, {a, b, c}},
                   {name_integer, {1, node()}}, {node_integer, {a, 1}}, {undefined, undefined}, {'fun', fun lists:map/2}]],
    sends(plain_reference, fun(X) -> {send(make_ref(), m, X), flush()} end),
    sends(alias, fun(X) -> A = alias(), R = send(A, m, X), unalias(A), {R, send(A, late, X), flush()} end),
    sends(alias_reply, fun(X) -> A = alias([reply]), {send(A, m1, X), send(A, m2, X), flush()} end),
    sends(alias_of_other, fun(X) -> P = collector(), P ! {alias, S}, A = receive {its_alias, Y} -> Y end, {send(A, m, X), collected(P)} end),
    sends(port, fun(X) ->
                        P = open_port({spawn, "cat"}, []),
                        R1 = send(P, {S, {command, "hi\n"}}, X), Data = receive {P, {data, D}} -> D after 5000 -> none end,
                        R2 = send(P, {S, close}, X), Closed = receive {P, closed} -> closed after 5000 -> none end,
                        {strip(R1, S), Data, strip(R2, S), Closed, send(P, m, X), flush()}
                end),
    sends(port_bad_message, fun(X) ->
                                    {Pid, Ref} = spawn_monitor(fun() -> P = open_port({spawn, "cat"}, []), S ! {returned, send(P, not_a_request, X)},
                                                                        receive after 6000 -> ok end end),
                                    R = receive {returned, Y} -> Y after 5000 -> none end,
                                    {R, receive {'DOWN', Ref, process, Pid, Why} -> Why after 4000 -> alive end}
                            end),
    %% the message is the term sent, whatever it is, and the result is it too
    Terms = [a, 1, 1 bsl 80, 1.5, [], [1 | 2], "string", {}, {a, {b}}, <<"bin">>, binary:copy(<<"x">>, 1000), <<1:3>>, #{}, #{a => [1]},
             maps:from_list([{I, I} || I <- seq(1, 100)]), fun lists:map/2, fun id/1, S, make_ref(), seq(1, 2000), deep(5000, y)],
    sends(contents_self, fun(X) -> [begin {r, R} = send(S, T, X), R =:= T andalso flush() =:= [T] end || T <- Terms] end),
    sends(contents_other, fun(X) -> P = collector(), Rs = [begin {r, R} = send(P, T, X), R =:= T end || T <- Terms], {Rs, collected(P) =:= Terms} end),
    sends(order_self, fun(X) -> [send(S, I, X) || I <- seq(1, 500)], flush() =:= seq(1, 500) end),
    sends(order_other, fun(X) -> P = collector(), [send(P, I, X) || I <- seq(1, 500)], collected(P) =:= seq(1, 500) end),
    %% every sender's messages arrive in its order, whatever the others do
    sends(order_many_senders,
          fun(X) ->
                  P = collector(),
                  Ps = [spawn_monitor(fun() -> [send(P, {W, I}, X) || I <- seq(1, 200)] end) || W <- [1, 2, 3, 4]],
                  [receive {'DOWN', Ref, process, Pid, Why} -> Why end || {Pid, Ref} <- Ps],
                  Got = collected(P),
                  {len(Got), [[I || {W1, I} <- Got, W1 =:= W] =:= seq(1, 200) || W <- [1, 2, 3, 4]]}
          end),
    %% a message overtakes nothing sent before it by the same process
    sends(order_with_exit, fun(X) ->
                                   P = spawn(fun() -> process_flag(trap_exit, true), S ! ready, loop([]) end),
                                   receive ready -> ok end,
                                   send(P, first, X), exit(P, signal), send(P, last, X),
                                   [case M of {'EXIT', F, Why} when F =:= S -> {'EXIT', Why}; _ -> M end || M <- collected(P)]
                           end).

strip({r, {P, X}}, P) -> {r, X}.

collector() -> spawn(fun() -> loop([]) end).
loop(Ms) ->
    receive
        {collect, From, Ref} -> From ! {Ref, reverse(Ms)};
        {alias, From} -> From ! {its_alias, alias()}, loop(Ms);
        M -> loop([M | Ms])
    end.
collected(P) -> Ref = make_ref(), P ! {collect, self(), Ref}, receive {Ref, Ms} -> Ms end.

dead() -> {P, M} = spawn_monitor(fun() -> ok end), receive {'DOWN', M, process, P, _} -> P end.

%% ---- wait

%% `F` runs in a process of its own with the messages `Ms` in its mailbox: its answer, then the mailbox.
wait(Label, Ms, F) ->
    record({wait, Label, all},
           fun() ->
                   S = self(),
                   {P, Ref} = spawn_monitor(fun() ->
                                                    [self() ! M || M <- Ms],
                                                    R = try_(F),
                                                    S ! {answer, self(), R, flush()}
                                            end),
                   R = receive {answer, P, Answer, Left} -> {Answer, left, Left}; {'DOWN', Ref, process, P, Why} -> {died, Why} end,
                   demonitor(Ref, [flush]),
                   R
           end).

later(Ms) -> later(20, Ms).
later(T, Ms) -> S = self(), spawn(fun() -> receive after T -> [S ! M || M <- Ms] end end).
%% each message 20 ms after the one before
in_pieces(Ms) -> S = self(), spawn(fun() -> [begin receive after 20 -> ok end, S ! M end || M <- Ms] end).

ms() -> erlang:monotonic_time(millisecond).

w(T) -> receive {want, X} -> {got, X} after T -> timeout end.

wait_cases() ->
    %% there already
    [wait({there, L}, Ms, fun() -> w(T) end)
     || T <- [0, 50, infinity],
        {L, Ms} <- [{{first, T}, [{want, 1}, b, c]}, {{later, T}, [a, {want, 1}, b, {want, 2}]}, {{last, T}, [a, b, {want, 1}]}]],
    %% never
    wait({zero, empty}, [], fun() -> w(0) end),
    wait({zero, other_messages}, [a, b], fun() -> w(0) end),
    wait({zero, literal}, [a, b], fun() -> receive {want, X} -> X after 0 -> timeout end end),
    wait({finite, empty}, [], fun() -> A = ms(), R = w(30), {R, ms() - A >= 30} end),
    wait({finite, other_messages}, [a, b], fun() -> A = ms(), R = w(30), {R, ms() - A >= 30} end),
    wait({finite, literal}, [a], fun() -> A = ms(), R = receive {want, X} -> X after 30 -> timeout end, {R, ms() - A >= 30} end),
    %% arrivals that do not match neither end the wait nor start it again
    wait({finite, others_arrive}, [a], fun() -> later(10, [b, c]), A = ms(), R = w(60), T = ms() - A, settle([b, c]), {R, T >= 60} end),
    %% arrives while waiting
    [wait({arrives, T}, [], fun() -> later([{want, 1}]), w(T) end) || T <- [5000, infinity, (1 bsl 32) - 1]],
    [wait({arrives_among_others, T}, [a], fun() -> later([b, {want, 1}, c]), R = w(T), settle([c]), R end) || T <- [5000, infinity]],
    wait({arrives, no_after}, [a], fun() -> later([b, {want, 1}]), receive {want, X} -> {got, X} end end),
    wait({arrives, in_pieces}, [], fun() -> in_pieces([b, c, {want, 1}]), w(5000) end),
    %% no clauses: the mailbox does not matter
    wait({sleep, zero}, [a, b], fun() -> receive after 0 -> slept end end),
    wait({sleep, finite}, [a, b], fun() -> A = ms(), receive after 30 -> {slept, ms() - A >= 30} end end),
    wait({sleep, variable}, [a, b], fun() -> T = id(30), A = ms(), receive after T -> {slept, ms() - A >= 30} end end),
    wait({sleep, arrivals}, [], fun() -> later(10, [a, b]), A = ms(), receive after 60 -> T = ms() - A, settle([a, b]), {slept, T >= 60} end end),
    %% one receive after the other: each looks at the mailbox from its start
    wait({twice, order}, [b, a, b, a], fun() -> [receive a -> a after 0 -> none end, receive b -> b after 0 -> none end, receive X -> X after 0 -> none end] end),
    wait({twice, after_timeout}, [a], fun() -> R = w(10), {R, receive a -> a after 0 -> none end} end),
    wait({all, order}, seq(1, 200), fun() -> flush() =:= seq(1, 200) end),
    %% a reply to a new reference, behind many messages
    wait({reference, reply}, seq(1, 100), fun() -> S = self(), Ref = make_ref(), spawn(fun() -> S ! {Ref, reply} end), R = receive {Ref, X} -> X after 5000 -> timeout end, {R, flush() =:= seq(1, 100)} end),
    %% a guard that fails for a message leaves it
    wait({guard, skips}, [1, x, 3], fun() -> receive N when N > 2, is_integer(N) -> N after 0 -> none end end),
    %% an exception in the body: the message is gone
    wait({body, raises}, [a, b], fun() -> receive a -> erlang:error(raised) after 0 -> none end end),
    %% a priority message goes before the ordinary ones, and stays behind earlier priority ones
    wait({priority, order}, [a, b], fun() -> A = alias([priority]), erlang:send(A, p1, [priority]), erlang:send(A, p2, [priority]), self() ! c, flush() end),
    wait({priority, select}, [a], fun() -> A = alias([priority]), erlang:send(A, {want, p}, [priority]), self() ! {want, o}, {w(0), w(0)} end),
    %% illegal timeouts matter only when the wait is reached
    [begin
         wait({illegal, L, empty}, [], fun() -> w(T) end),
         wait({illegal, L, other_messages}, [a], fun() -> w(T) end),
         wait({illegal, L, match_there}, [a, {want, 1}], fun() -> w(T) end),
         wait({illegal, L, sleep}, [a], fun() -> receive after T -> slept end end)
     end || {L, T} <- [{negative, -1}, {too_big, 1 bsl 32}, {big, 1 bsl 80}, {neg_big, -(1 bsl 80)}, {atom, never}, {float, 1.0}, {nil, []}, {string, "1"}, {tuple, {1}}]].

%% until the messages `Ms` are there too (they come from another process), leaving the mailbox as it is
settle(Ms) ->
    {messages, All} = process_info(self(), messages),
    case [M || M <- Ms, not member(M, All)] of [] -> ok; _ -> receive after 1 -> settle(Ms) end end.

%% ---- no other module is linked

flush() -> receive M -> [M | flush()] after 0 -> [] end.
seq(N, M) when N > M -> [];
seq(N, M) -> [N | seq(N + 1, M)].
reverse(L) -> reverse(L, []).
reverse([H | T], A) -> reverse(T, [H | A]);
reverse([], A) -> A.
sort([]) -> [];
sort([P | T]) -> sort([X || X <- T, X < P]) ++ [P | sort([X || X <- T, X >= P])].
len(L) -> len(L, 0).
len([_ | T], N) -> len(T, N + 1);
len([], N) -> N.
member(X, [X | _]) -> true;
member(X, [_ | T]) -> member(X, T);
member(_, []) -> false.
deep(0, T) -> T;
deep(N, T) -> deep(N - 1, {T}).
