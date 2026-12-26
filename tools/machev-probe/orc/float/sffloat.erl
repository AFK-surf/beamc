-module(sffloat).
-export([main/0]).
%% R-RT-FLOAT-FINITE (TCB-ORACLE): what makes a float answers a finite one or refuses. calltypes.sh runs
%% this under orc.py, which decodes every builtin's result and arguments and every message; ana.py
%% fails (exit 4) on a float whose exponent is all ones. Each float made here goes through the process
%% dictionary, so that one made without a runtime entry (arithmetic, a binary match) is read too.
%% Operands come from the dictionary: erlc folds nothing. A refusal that does not come, or a float that
%% should match and does not, ends the program with status 3 (calltypes.sh: exit 2).
-define(NO(E), ok = try bad(?LINE, E) catch error:badarg -> ok; error:badarith -> ok end).

main() ->
    put(i, 3), put(d, 2.0), put(neg, -1.5), put(zero, 0.0),
    put(l309, "1.0e309"), put(b309, <<"-1.0e309">>),
    put(top, 1 bsl 1023), put(over, 1 bsl 1024),
    put(max, binary_to_float(<<"1.7976931348623157e308">>)),
    conversions(), arithmetic(), math(), terms(), segments(), message(),
    erlang:display(sffloat_ok),
    ok.

conversions() ->
    yes(get(max)),
    yes(float(get(i))), yes(float(get(top))), yes(float(-get(top))),
    ?NO(float(get(over))), ?NO(float(-get(over))),
    yes(list_to_float("2.5")), yes(binary_to_float(<<"-4.9e-324">>)),
    ?NO(list_to_float(get(l309))), ?NO(binary_to_float(get(b309))),
    yes(abs(get(neg))).

arithmetic() ->
    Max = get(max), I = get(i), D = get(d), Zero = get(zero),
    yes(I / D), yes(1.5 * I), yes(Max - Max), yes(Max / D), yes(-Max), yes(Max + 1),
    ?NO(Max + Max), ?NO(-Max - Max), ?NO(Max * D), ?NO(I * Max), ?NO(Max / 0.5),
    ?NO(D / Zero), ?NO(Zero / Zero), ?NO(get(over) * D).

math() ->
    Max = get(max), I = get(i), D = get(d), Zero = get(zero),
    yes(math:sqrt(D)), yes(math:sqrt(Max)), yes(math:exp(D)), yes(math:log(Max)), yes(math:pow(D, 1023)),
    yes(math:sin(Max)), yes(math:atan2(Zero, Zero)), yes(math:fmod(Max, I)), yes(math:floor(get(neg))),
    yes(math:tanh(Max)), yes(math:pi()),
    ?NO(math:sqrt(get(neg))), ?NO(math:exp(1000 * I)), ?NO(math:log(Zero)), ?NO(math:pow(D, 1024)),
    ?NO(math:cosh(Max)), ?NO(math:acos(D)), ?NO(math:fmod(D, Zero)), ?NO(math:atanh(D / D)).

%% External terms: NEW_FLOAT_EXT (70) and FLOAT_EXT (99, 31 bytes of text).
terms() ->
    put(t1, <<131, 70, 16#3FF8000000000000:64>>), put(t2, <<131, 70, 16#7FEFFFFFFFFFFFFF:64>>),
    put(t3, <<131, 70, 1:64>>), put(t4, <<131, 99, "2.50000000000000000000e+00", 0:40>>),
    yes(binary_to_term(get(t1))), yes(binary_to_term(get(t2))), yes(binary_to_term(get(t3))),
    yes(binary_to_term(get(t4))),
    put(n1, <<131, 70, 16#7FF8000000000000:64>>), put(n2, <<131, 70, 16#7FF0000000000000:64>>),
    put(n3, <<131, 70, 16#FFF0000000000000:64>>), put(n4, <<131, 99, "1.00000000000000000000e+400", 0:32>>),
    put(n5, <<131, 104, 1, 70, 16#7FF0000000000001:64>>),
    ?NO(binary_to_term(get(n1))), ?NO(binary_to_term(get(n2))), ?NO(binary_to_term(get(n3))),
    ?NO(binary_to_term(get(n4))), ?NO(binary_to_term(get(n5))).

%% A float segment of an infinity or a NaN does not match, and one that overflows its
%% size is built as an infinity's bits (OTP 29.1.2): no float.
segments() ->
    put(s64, <<16#7FEFFFFFFFFFFFFF:64>>), put(s32, <<16#7F7FFFFF:32>>), put(s16, <<16#7BFF:16>>),
    <<A/float>> = get(s64), <<B:32/float>> = get(s32), <<C:16/float>> = get(s16),
    yes(A), yes(B), yes(C),
    put(b1, <<16#7FF0000000000000:64>>), put(b2, <<16#FFF8000000000000:64>>),
    put(b3, <<16#7F800000:32>>), put(b4, <<16#7FC00000:32>>), put(b5, <<16#7C00:16>>), put(b6, <<16#FE00:16>>),
    unmatched(?LINE, get(b1)), unmatched(?LINE, get(b2)), unmatched(?LINE, get(b3)),
    unmatched(?LINE, get(b4)), unmatched(?LINE, get(b5)), unmatched(?LINE, get(b6)),
    unmatched(?LINE, <<(get(max)):32/float>>), unmatched(?LINE, <<(get(max)):16/float>>),
    ?NO(<<(get(over)):64/float>>).

unmatched(Line, <<F:64/float>>) -> bad(Line, F);
unmatched(Line, <<F:32/float>>) -> bad(Line, F);
unmatched(Line, <<F:16/float>>) -> bad(Line, F);
unmatched(_, _) -> ok.

message() ->
    self() ! {f, 1.5 * get(i), [get(max)]},
    receive {f, X, [Y]} -> yes(X), yes(Y) end.

yes(F) when is_float(F) -> put(v, F), F = get(v), ok;
yes(Other) -> bad(0, Other).

bad(Line, What) -> erlang:display({sffloat_bad, Line, What}), halt(3).
