-module(sfxx).
%% U-APPLY-MFA-XEXTRA (C25, xxrun.sh): calls of packed arity 17 and 20 into the on_load module
%% sfxx_t, so arguments 16.. are in `ctx.x_extra` (MachEv `xWord`: x_extra[j - 16]), with boxed
%% terms in x15 and in the buffer. Every second round first receives a large message from another
%% process (it stays in a heap fragment, `frag_gc_due`), so the thunk's resolver collects with
%% liveX = the arity (`resolve_mfa_impl`, `gc::collect_at_call`) and the buffer's roots move.
-export([main/0, id/1]).
id(X) -> X.
main() ->
    R = rounds(40, []),
    erlang:display({sfxx, length(R), lists:usort(R)}).
big(I) ->
    Self = self(),
    spawn(fun() -> Self ! {sfxx_big, I, erlang:make_tuple(200000, I)} end),
    receive {sfxx_big, I, B} -> B end.
rounds(0, Acc) -> Acc;
rounds(I, Acc) ->
    T = {id(t), id(1)}, L = [id(2), id(3)], B = list_to_binary(id("sf")), Bg = id(1 bsl 70),
    %% the last thing before the calls: nothing allocates between it and the thunk
    Frag = case I rem 2 of 0 -> big(I); 1 -> erlang:make_tuple(id(60000), id(I)) end,
    R17 = sfxx_t:a17(id(1), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, T, L),
    Frag2 = case I rem 2 of 0 -> big(I); 1 -> {} end,
    R20 = sfxx_t:a20(id(1), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, L, T, B, Bg, id(20)),
    _ = id(tuple_size(Frag) + tuple_size(Frag2)),
    rounds(I - 1, [{R17, R20} | Acc]).
