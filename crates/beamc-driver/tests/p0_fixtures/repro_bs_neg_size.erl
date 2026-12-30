-module(repro_bs_neg_size).
-export([main/0]).

neg_int(N) ->
    try <<1:N/unit:8>> of
        B -> {ok, B}
    catch
        error:badarg -> badarg
    end.

neg_bin(Bin, N) ->
    try <<Bin:N/binary>> of
        B -> {ok, B}
    catch
        error:badarg -> badarg
    end.

neg_float(N) ->
    try <<1.5:N/float>> of
        B -> {ok, B}
    catch
        error:badarg -> badarg
    end.

main() ->
    Bin = <<"hello">>,
    R1 = neg_int(-1),
    R2 = neg_int(-100),
    R3 = neg_bin(Bin, -1),
    R4 = neg_bin(Bin, -8),
    R5 = neg_float(-64),
    R6 = neg_bin(Bin, 100),
    R7 = neg_int(-1000000),
    R8 = <<Bin:2/binary, 65:8>>,
    erlang:display({R1, R2, R3, R4, R5, R6, R7, R8}),
    ok.
