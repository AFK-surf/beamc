%% `erlc +deterministic flow_map.erl` (OTP 29.1.2): `put_map_assoc`, `put_map_exact`, `has_map_fields` and
%% `get_map_elements` (of constant keys and of a register key).
-module(flow_map).
-export([put/3, set/2, has/1, get/1, two/2]).

put(M, K, V) -> M#{K => V, a => 1}.
set(M, V) -> M#{a := V}.
has(#{a := _}) -> yes;
has(_) -> no.
get(#{a := A, b := B}) -> {A, B};
get(_) -> none.
two(M, K) ->
    case M of
        #{K := V} -> V;
        _ -> M
    end.
