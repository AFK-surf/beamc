%% `erlc +deterministic flow_ops.erl` (OTP 29): `is_eq_exact` and `is_ne_exact` against an
%% atom, `trim`, and the four opcodes that raise. `flow_cmp.erl` has the comparisons that call the runtime.
-module(flow_ops).
-export([eq/1, either/2, trimmed/2, match/1, clause/1, branch/1, field/1]).
-record(r, {f}).
eq(X) when X =:= a -> same;
eq(_) -> other.
either(X, Y) when X =:= a; Y =:= a -> same;
either(_, _) -> other.
trimmed(X, Y) ->
    match(X),
    eq(Y),
    match(X),
    ok.
match(X) ->
    {ok, _} = pair(X),
    ok.
clause(X) ->
    case kind(X) of
        one -> first;
        two -> second
    end.
branch(X) ->
    K = kind(X),
    if
        K =:= one -> first;
        K =:= two -> second
    end.
field(X) -> X#r.f.
pair(b) -> error;
pair(X) -> {ok, X}.
kind(a) -> one;
kind(b) -> two;
kind(_) -> three.
