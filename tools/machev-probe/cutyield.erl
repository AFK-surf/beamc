%% cutrt.sh's program for the builtins that give up the processor part-way through what they are given, under --cut-switch:
%% `++`/2, `--`/2, length/1, lists:member/2, lists:keyfind/3, lists:keymember/3, lists:keysearch/3, lists:reverse/2,
%% list_to_binary/1, iolist_to_binary/1, binary_to_list/1, list_to_float/1, binary_to_float/1, float_to_list/2, float_to_binary/2,
%% ets:new/2, alias/1, error/3 (which raises, to the same function) and maps:from_list/1, each called 64 times from a frame that holds its arguments, on a list of 2,049 pairs or 8,192 options (of error/3 2,048), or
%% a text of 8,192. Also one ets:insert/2 of all 2,049 pairs (a turn handles at most 512); maps:keys/1 and maps:merge/2 as often on a map of 2,048; and setelement/3, insert_element/3 and
%% delete_element/2 256 times each on a tuple of 290 elements, which insert_element/3 grew from a pair. The calls of one builtin
%% together cost more than a slice (4,000 reductions, about 16 elements each), so that the process is switched out in one of them
%% (cutrt.py asks for it, SWITCHED); one list that long would be past what the probe decodes (PROBE_DECODE_LIMIT), and nothing
%% said of it. A wrong answer matches no clause (Raise); `_` is in the patterns since one without would be a literal. No function
%% has two calls before its last one, as in cutheap, and each builtin has one of its own (do_app/2 and so on): the build found no
%% certificate for one function with all of them (nomatch:exception-propagation). A builtin in a guard is outside the certified
%% opcodes.
-module(cutyield).
-export([main/0]).
-compile(no_type_opt).
main() -> L = pair(a), long(L).
long(L) -> M = x2048(L), pairs(M).
pairs(L) -> B = pair(b), pairs(L, B).
pairs(L, B) -> M = app(L, B), table(M, B).
table(M, B) -> T = ets:new(cutyield, []), fill(T, M, B).
fill(T, M, B) -> true = ets:insert(T, M), run(app, M, B).
run(app, L, B) -> x64(app, L, B), run(sub, L, B);
run(sub, L, B) -> x64(sub, L, B), run(len, L, B);
run(len, L, B) -> x64(len, L, B), run(mem, L, B);
run(mem, L, B) -> x64(mem, L, B), run(key, L, B);
run(key, L, B) -> x64(key, L, B), run(keymem, L, B);
run(keymem, L, B) -> x64(keymem, L, B), run(keysearch, L, B);
run(keysearch, L, B) -> x64(keysearch, L, B), run(rev, L, B);
run(rev, L, B) -> x64(rev, L, B), run(from_list, L, B);
run(from_list, L, B) -> x64(from_list, L, B), wide();
run(set, T, X) -> x256(set, T, X), run(insert, T, X);
run(insert, T, X) -> x256(insert, T, X), run(delete, T, X);
run(delete, T, X) -> x256(delete, T, X), map();
run(keys, M, N) -> x64(keys, M, N), run(merge, M, N);
run(merge, M, N) -> x64(merge, M, N), bytes();
run(bin, L, B) -> x64(bin, L, B), run(iobin, L, B);
run(iobin, L, B) -> x64(iobin, L, B), run(list, L, B);
run(list, L, B) -> x64(list, L, B), digits();
run(float, L, B) -> x64(float, L, B), run(float2, L, B);
run(float2, L, B) -> x64(float2, L, B), options();
run(float_list, F, O) -> x64(float_list, F, O), run(float_bin, F, O);
run(float_bin, F, O) -> x64(float_bin, F, O), tables();
run(new, N, O) -> x64(new, N, O), aliases();
run(alias, O, X) -> x64(alias, O, X), infos(X);
run(error, X, O) -> x64(error, X, O), erlang:halt(0, []).
tables() -> L = byte(public), tables(L).
tables(L) -> M = x4096(L), tables2(M).
tables2(M) -> L = app(M, M), run(new, cutyield, L).
aliases() -> L = byte(reply), aliases(L).
aliases(L) -> M = x4096(L), aliases2(M).
aliases2(M) -> L = app(M, M), run(alias, L, late).
infos(X) -> L = pair(X), infos1(X, L).
infos1(X, L) -> M = maps:from_list(L), infos(X, M).
infos(X, M) -> L = byte({error_info, M}), infos2(X, L).
infos2(X, L) -> M = x2048(L), run(error, X, M).
digits() -> L = byte($7), digits(L).
digits(L) -> M = x4096(L), digits2(M).
digits2(M) -> L = app(M, M), text([$1, $. | L]).
text(L) -> B = erlang:list_to_binary(L), run(float, L, B).
options() -> L = byte($5), options(L).
options(L) -> F = erlang:list_to_float([$1, $. | L]), options2(F).
options2(F) -> L = byte(short), options3(F, L).
options3(F, L) -> M = x4096(L), options4(F, M).
options4(F, M) -> L = app(M, M), run(float_list, F, L).
wide() -> T = two(a), wide(T).
wide(T) -> U = grow256(T), wide2(U).
wide2(T) -> U = grow32(T), run(set, U, b).
map() -> L = numbers(2048, []), map(L).
map(L) -> M = maps:from_list(L), run(keys, M, M).
bytes() -> L = byte($a), bytes(L).
bytes(L) -> M = x4096(L), bytes2(M).
bytes2(L) -> M = app(L, L), pack(M).
pack(L) -> B = erlang:list_to_binary(L), run(bin, L, B).
do(app, A, B) -> do_app(A, B);
do(sub, A, B) -> do_sub(A, B);
do(len, A, B) -> do_len(A, B);
do(mem, A, B) -> do_mem(A, B);
do(key, A, B) -> do_key(A, B);
do(keymem, A, B) -> do_keymem(A, B);
do(keysearch, A, B) -> do_keysearch(A, B);
do(rev, A, B) -> do_rev(A, B);
do(bin, A, B) -> do_bin(A, B);
do(iobin, A, B) -> do_iobin(A, B);
do(list, A, B) -> do_list(A, B);
do(from_list, A, B) -> do_from_list(A, B);
do(set, A, B) -> do_set(A, B);
do(insert, A, B) -> do_insert(A, B);
do(delete, A, B) -> do_delete(A, B);
do(keys, A, B) -> do_keys(A, B);
do(merge, A, B) -> do_merge(A, B);
do(float, A, B) -> do_float(A, B);
do(float2, A, B) -> do_float2(A, B);
do(float_list, A, B) -> do_float_list(A, B);
do(float_bin, A, B) -> do_float_bin(A, B);
do(new, A, B) -> do_new(A, B);
do(alias, A, B) -> do_alias(A, B);
do(error, A, B) -> do_error(A, B).
do_app(L, B) -> R = L ++ B, front(R).
do_sub(L, B) -> R = L -- B, front(R).
do_len(L, _) -> R = length(L), two049(R).
do_mem(L, [X | _]) -> R = lists:member(X, L), yes(R).
do_key(L, _) -> R = lists:keyfind(b, 1, L), back(R).
do_keymem(L, _) -> R = lists:keymember(b, 1, L), yes(R).
do_keysearch(L, _) -> R = lists:keysearch(b, 1, L), found(R).
do_rev(L, B) -> R = lists:reverse(L, B), turned(R).
do_bin(L, _) -> R = erlang:list_to_binary(L), binary(R).
do_iobin(L, _) -> R = erlang:iolist_to_binary(L), binary(R).
do_list(_, B) -> R = erlang:binary_to_list(B), chars(R).
do_from_list(L, _) -> R = maps:from_list(L), some(R).
do_set(T, X) -> R = setelement(1, T, X), begins(R, X).
do_insert(T, X) -> R = erlang:insert_element(1, T, X), begins(R, X).
do_delete(T, _) -> R = erlang:delete_element(1, T), begins(R, a).
do_keys(M, _) -> R = maps:keys(M), two048(R).
do_merge(M, N) -> R = maps:merge(M, N), some(R).
do_float(L, _) -> R = erlang:list_to_float(L), a_float(R).
do_float2(_, B) -> R = erlang:binary_to_float(B), a_float(R).
do_float_list(F, O) -> R = erlang:float_to_list(F, O), begins1(R).
do_float_bin(F, O) -> R = erlang:float_to_binary(F, O), binary(R).
do_new(N, O) -> R = ets:new(N, O), ref(R).
do_alias(O, _) -> R = erlang:alias(O), ref(R).
do_error(X, O) -> R = try erlang:error(X, [X | X], O) catch error:E -> E end, same(R, X).
front([{a, _}, {a, _} | _]) -> ok.
two049(2049) -> ok.
yes(true) -> ok.
back({b, _}) -> ok.
found({value, {b, _}}) -> ok.
turned([{b, _}, {a, _} | _]) -> ok.
binary(B) when is_binary(B) -> ok.
ref(R) when is_reference(R) -> ok.
chars([$a, $a | _]) -> ok.
a_float(F) when is_float(F) -> ok.
begins1([$1 | _]) -> ok.
some(M) -> N = map_size(M), many(N).
many(2) -> ok;
many(2048) -> ok.
begins(T, X) -> E = element(1, T), same(E, X).
same(X, X) -> ok.
two048(L) -> N = length(L), many(N).
x256(F, A, B) -> x128(F, A, B), x128(F, A, B).
x128(F, A, B) -> x64(F, A, B), x64(F, A, B).
x64(F, A, B) -> x32(F, A, B), x32(F, A, B).
x32(F, A, B) -> x16(F, A, B), x16(F, A, B).
x16(F, A, B) -> x8(F, A, B), x8(F, A, B).
x8(F, A, B) -> x4(F, A, B), x4(F, A, B).
x4(F, A, B) -> x2(F, A, B), x2(F, A, B).
x2(F, A, B) -> do(F, A, B), do(F, A, B).
pair(A) -> [{A, A}].
byte(B) -> [B].
x2048(L) -> M = x64(L), x32(M).
x32(L) -> M = x8(L), x4(M).
x4096(L) -> M = x64(L), x64(M).
x64(L) -> M = x8(L), x8(M).
x8(L) -> M = app(L, L), x4(M).
x4(L) -> M = app(L, L), app(M, M).
app(A, B) -> A ++ B.
two(X) -> {X, X}.
grow256(T) -> U = grow128(T), grow128(U).
grow128(T) -> U = grow64(T), grow64(U).
grow64(T) -> U = grow32(T), grow32(U).
grow32(T) -> U = grow16(T), grow16(U).
grow16(T) -> U = grow8(T), grow8(U).
grow8(T) -> U = grow4(T), grow4(U).
grow4(T) -> U = grow2(T), grow2(U).
grow2(T) -> U = grow(T), grow(U).
grow(T) -> erlang:insert_element(1, T, a).
numbers(0, L) -> L;
numbers(N, L) -> M = N - 1, numbers(M, [{N, N} | L]).
