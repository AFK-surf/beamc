%% cutrt.sh's program for the builtins that give up the processor part-way through a long list, under --cut-switch: `++`/2, `--`/2,
%% length/1, lists:member/2, lists:keyfind/3, lists:keymember/3, lists:keysearch/3, lists:reverse/2, list_to_binary/1,
%% iolist_to_binary/1 and binary_to_list/1. Each is called 64 times from a frame that holds its arguments, on a list of 2,049 pairs or 8,192 bytes. The calls of one builtin together cost more
%% than a slice (4,000 reductions, about 16 elements each), so that the process is switched out in one of them (cutrt.py asks for it,
%% SWITCHED); one list that long would be past what the probe decodes (PROBE_DECODE_LIMIT), and nothing said of it. The maps'
%% are in cutmap. A wrong answer matches no
%% clause (Raise); `_` is in the patterns since one without would be a literal. No function has two calls before its last one, as in
%% cutheap; no two clauses of do/3 side by side have the same last call, which the build refuses (nomatch:exception-propagation).
-module(cutyield).
-export([main/0]).
-compile(no_type_opt).
main() -> L = pair(a), long(L).
long(L) -> M = x2048(L), pairs(M).
pairs(L) -> B = pair(b), pairs(L, B).
pairs(L, B) -> M = app(L, B), run(app, M, B).
run(app, L, B) -> x64(app, L, B), run(sub, L, B);
run(sub, L, B) -> x64(sub, L, B), run(len, L, B);
run(len, L, B) -> x64(len, L, B), run(mem, L, B);
run(mem, L, B) -> x64(mem, L, B), run(key, L, B);
run(key, L, B) -> x64(key, L, B), run(keymem, L, B);
run(keymem, L, B) -> x64(keymem, L, B), run(search, L, B);
run(search, L, B) -> x64(search, L, B), run(rev, L, B);
run(rev, L, B) -> x64(rev, L, B), bytes();
run(bin, L, B) -> x64(bin, L, B), run(iobin, L, B);
run(iobin, L, B) -> x64(iobin, L, B), run(list, L, B);
run(list, L, B) -> x64(list, L, B), erlang:halt(0, []).
bytes() -> L = byte($a), bytes(L).
bytes(L) -> M = x4096(L), bytes2(M).
bytes2(L) -> M = app(L, L), pack(M).
pack(L) -> B = erlang:list_to_binary(L), run(bin, L, B).
do(app, L, B) -> R = L ++ B, front(R);
do(sub, L, B) -> R = L -- B, front(R);
do(len, L, _) -> R = length(L), two049(R);
do(mem, L, [X | _]) -> R = lists:member(X, L), yes(R);
do(key, L, _) -> R = lists:keyfind(b, 1, L), back(R);
do(keymem, L, _) -> R = lists:keymember(b, 1, L), yes(R);
do(search, L, _) -> R = lists:keysearch(b, 1, L), found(R);
do(rev, L, B) -> R = lists:reverse(L, B), turned(R);
do(bin, L, _) -> R = erlang:list_to_binary(L), binary(R);
do(iobin, L, _) -> R = erlang:iolist_to_binary(L), packed(R);
do(list, _, B) -> R = erlang:binary_to_list(B), chars(R).
front([{a, _}, {a, _} | _]) -> ok.
two049(2049) -> ok.
yes(true) -> ok.
back({b, _}) -> ok.
found({value, {b, _}}) -> ok.
turned([{b, _}, {a, _} | _]) -> ok.
binary(B) when is_binary(B) -> ok.
packed(B) when is_binary(B) -> ok.
chars([$a, $a | _]) -> ok.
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
