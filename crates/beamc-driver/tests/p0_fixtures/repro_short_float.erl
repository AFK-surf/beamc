-module(repro_short_float).
-export([main/0]).

pow2(N) ->
    math:pow(2.0, N).

main() ->
    <<SubMin/float>> = <<1:64/unsigned>>,
    <<NormMin/float>> = <<16#0010000000000000:64/unsigned>>,
    <<MaxF/float>> = <<16#7FEFFFFFFFFFFFFF:64/unsigned>>,
    Floats = [
        pow2(-25),
        pow2(-24),
        pow2(-26),
        pow2(-23),
        pow2(-52),
        pow2(-53),
        pow2(-100),
        pow2(53),
        pow2(54),
        pow2(55),
        pow2(60),
        pow2(100),
        SubMin,
        NormMin,
        MaxF,
        0.1,
        0.0,
        -0.0,
        1.0e23,
        1.0e-5,
        1.0e-4
    ],
    Res = [float_to_binary(F, [short]) || F <- Floats],
    erlang:display(Res),
    ok.
