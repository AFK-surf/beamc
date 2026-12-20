-module(sffloat).
-export([main/0]).
%% C5 (META-RT, lead 12-17): oracle values carrying floats. Operands come from the process
%% dictionary so nothing is folded at compile time; orc.py decodes every BIF / NIF return and
%% every received message, ana.py counts floats and non-finite ones (R4).
main() ->
    put(i, 3), put(d, 2.0), put(s, "2.5"), put(b, <<"1.25e3">>),
    put(t_new, <<131, 70, 16#3FF8000000000000:64>>),            % NEW_FLOAT_EXT 1.5
    Fs = lists:flatten(io_lib:format("~.20e", [2.5])),
    put(t_old, list_to_binary([131, 99, Fs, lists:duplicate(31 - length(Fs), 0)])), % FLOAT_EXT 2.5
    put(t_nan, <<131, 70, 16#7FF8000000000000:64>>),            % NEW_FLOAT_EXT NaN
    put(t_inf, <<131, 70, 16#7FF0000000000000:64>>),            % NEW_FLOAT_EXT +Inf
    F1 = float(get(i)),
    F2 = math:sqrt(get(d)),
    F3 = list_to_float(get(s)),
    F4 = binary_to_float(get(b)),
    F5 = get(i) / get(d),
    self() ! {f, 1.5 * get(i)},
    M = receive {f, X} -> X end,
    T1 = binary_to_term(get(t_new)),
    T2 = binary_to_term(get(t_old)),
    Nan = try binary_to_term(get(t_nan)) catch C1:E1 -> {C1, E1} end,
    Inf = try binary_to_term(get(t_inf)) catch C2:E2 -> {C2, E2} end,
    erlang:display({F1, F2, F3, F4, F5, M, T1, T2, Nan, Inf}),
    ok.
