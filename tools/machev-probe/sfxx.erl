-module(sfxx).
%% U-APPLY-MFA-XEXTRA (C25, xxrun.sh): calls of packed arity 17 and 20 into the on_load module
%% sfxx_t, so arguments 16.. are in `ctx.x_extra` (MachEv `xWord`: x_extra[j - 16]), with boxed
%% terms in x15 and in the buffer. Each round is a process of its own; every second one receives a large
%% message from another before each of the calls (it stays in a heap fragment, `frag_gc_due`: larger
%% than the young block, and with it no more than is collected at once), so the thunk's resolver
%% collects with liveX = the arity (`resolve_mfa_impl`, `gc::collect_at_call`) and the buffer's roots
%% move.
-export([main/0, id/1]).
id(X) -> X.
main() ->
    R = lists:append([own(fun() -> rounds(I, I - 1, []) end) || I <- lists:seq(1, 40)]),
    erlang:display({sfxx, length(R), lists:usort(R)}).
big(I, Size) ->
    Self = self(),
    spawn(fun() -> Self ! {sfxx_big, I, erlang:make_tuple(Size, I)} end),
    receive {sfxx_big, I, B} -> B end.
own(F) ->
    Self = self(),
    spawn(fun() -> Self ! {sfxx_own, F()} end),
    receive {sfxx_own, R} -> R end.
rounds(Last, Last, Acc) -> Acc;
rounds(I, Last, Acc) ->
    T = {id(t), id(1)}, L = [id(2), id(3)], B = list_to_binary(id("sf")), Bg = id(1 bsl 70),
    %% the last thing before the calls: nothing allocates between it and the thunk
    Frag = case I rem 2 of 0 -> big(I, 40000); 1 -> erlang:make_tuple(id(60000), id(I)) end,
    R17 = sfxx_t:a17(id(1), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, T, L),
    Frag2 = case I rem 2 of 0 -> big(I, 80000); 1 -> {} end,
    R20 = sfxx_t:a20(id(1), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, L, T, B, Bg, id(20)),
    _ = id(tuple_size(Frag) + tuple_size(Frag2)),
    rounds(I - 1, Last, [{R17, R20} | Acc]).
