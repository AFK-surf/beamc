-module(e2e_apply_operand_gc).
-export([main/0]).

%% `apply(M, F, Args)` with a boxed non-atom `M` or `F` raises `badarg` whose
%% first stacktrace frame is `{erlang, apply, [M, F, Args], _}`. `M` and `F` reach
%% the runtime resolver outside every GC root, so a collection the resolver runs
%% first (the large binary below makes the heap ask for one) must not leave that
%% frame holding their pre-collection addresses.
main() ->
    erlang:display(loop(200, 0)).

loop(0, Bad) ->
    Bad;
loop(N, Bad) ->
    M = {mod, N, [N]},
    F = {fn, [N, N]},
    B = binary:copy(<<N:8>>, 400000),
    Bad1 = Bad + check(M, f, B) + check(m, F, B),
    loop(N - 1, Bad1).

check(M, F, B) ->
    try call(M, F, B) of
        _ -> 1
    catch
        error:badarg:Stack ->
            case Stack of
                [{erlang, apply, [M2, F2, [B2]], _} | _] when M2 =:= M, F2 =:= F, B2 =:= B -> 0;
                _ -> 1
            end
    end.

call(M, F, B) ->
    apply(M, F, [B]).
