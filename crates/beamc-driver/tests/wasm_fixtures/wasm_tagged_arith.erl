-module(wasm_tagged_arith).
-export([matrix/0, random/0, add/2, sub/2]).

-define(MIN_SMALL, (-(1 bsl 59))).
-define(MAX_SMALL, ((1 bsl 59) - 1)).
-define(ROW(C),
    {C, fun(X) -> X + (C) end, fun(X) -> (C) + X end,
        fun(X) -> X - (C) end, fun(X) -> (C) - X end}).

matrix() ->
    Rows = [?ROW(?MIN_SMALL), ?ROW(?MIN_SMALL + 1), ?ROW(-1), ?ROW(0), ?ROW(1),
            ?ROW(?MAX_SMALL - 1), ?ROW(?MAX_SMALL), ?ROW(?MIN_SMALL - 1),
            ?ROW(?MAX_SMALL + 1), ?ROW(2.5), ?ROW(bad_input)],
    erlang:display([compare(A, B) || A <- Rows, B <- Rows]).

compare({A, AddR, AddL, SubR, SubL}, {B, _, _, _, _}) ->
    {safe(fun add/2, B, A), safe(AddR, B), safe(AddL, B),
     safe(fun sub/2, B, A), safe(SubR, B), safe(SubL, B),
     guarded_add(A, B), guarded_sub(A, B)}.

safe(F, X) ->
    try {ok, F(X)}
    catch Class:Reason -> {Class, Reason}
    end.

safe(F, A, B) ->
    try {ok, F(A, B)}
    catch Class:Reason -> {Class, Reason}
    end.

add(A, B) -> A + B.
sub(A, B) -> A - B.

guarded_add(A, B) when A + B >= 0 -> nonnegative;
guarded_add(_, _) -> guard_failure.

guarded_sub(A, B) when A - B >= 0 -> nonnegative;
guarded_sub(_, _) -> guard_failure.

random() ->
    erlang:display({1000000, random(1000000, 16#bc08, 0)}).

random(0, _, Checksum) -> Checksum;
random(N, S0, Checksum) ->
    S1 = next(S0),
    S2 = next(S1),
    A = boundary(S1),
    B = boundary(S2),
    Sum = add(A, B),
    Diff = sub(A, B),
    Next = (Checksum * 33 + Sum + 3 * Diff) band 16#ffffffff,
    random(N - 1, S2, Next).

next(S) ->
    (S * 1664525 + 1013904223) band 16#ffffffff.

boundary(S) ->
    Offset = ((S bsr 3) band 511) - 256,
    case (S bsr 16) rem 3 of
        0 -> ?MIN_SMALL + Offset;
        1 -> ?MAX_SMALL + Offset;
        2 -> Offset
    end.
