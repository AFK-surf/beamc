%% `bnot` of an integer at the bignum limit raises `system_limit`. The operand's type alone does not
%% rule the failure out, so the handler and the guard's fail label stay reachable.
-module(e2e_bnot_limit).
%% Exported, so that erlc keeps the `is_integer` tests, from which the compiler learns the type.
-export([main/0, caught/1, guarded/1]).

main() ->
    Max = max_integer(id(4194240)),
    erlang:display({caught_max, caught(Max)}),
    erlang:display({caught_min, caught(-Max)}),
    erlang:display({caught_small, caught(id(5))}),
    erlang:display({guard_max, guarded(Max)}),
    erlang:display({guard_min, guarded(-Max)}),
    erlang:display({guard_small, guarded(id(5))}).

%% 2^Bits - 1, without computing 2^Bits, which is past the limit for the largest Bits.
max_integer(Bits) ->
    Half = 1 bsl (Bits - 1),
    Half + (Half - 1).

caught(X) when is_integer(X) ->
    try bnot X of
        Y -> sign(Y)
    catch
        Class:Reason -> {Class, Reason}
    end.

guarded(X) when is_integer(X) ->
    if
        bnot X < 0 -> negative;
        bnot X >= 0 -> non_negative;
        true -> failed
    end.

sign(Y) when Y < 0 -> negative;
sign(_) -> non_negative.

id(X) -> X.
