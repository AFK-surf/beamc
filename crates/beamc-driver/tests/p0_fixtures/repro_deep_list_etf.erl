-module(repro_deep_list_etf).
-export([main/0]).

build_left(0, Acc) -> Acc;
build_left(N, Acc) -> build_left(N - 1, [Acc, N]).

build_tup(0, Acc) -> Acc;
build_tup(N, Acc) -> build_tup(N - 1, {Acc}).

main() ->
    DeepL = build_left(50000, 0),
    B1 = term_to_binary(DeepL),
    BackL = binary_to_term(B1),
    EqL = (DeepL =:= BackL),
    HL = (erlang:phash2(DeepL) =:= erlang:phash2(BackL)),
    DeepT = build_tup(50000, 1),
    DeepT2 = build_tup(50000, 2),
    B2 = term_to_binary(DeepT),
    BackT = binary_to_term(B2),
    EqT = (DeepT =:= BackT),
    LtT = (DeepT < DeepT2),
    Tab = ets:new(deep_ets, [ordered_set]),
    true = ets:insert(Tab, {1, DeepL, DeepT}),
    [{1, GL, GT}] = ets:lookup(Tab, 1),
    EtsOk = (GL =:= DeepL) andalso (GT =:= DeepT),
    true = ets:delete(Tab),
    erlang:display({EqL, HL, EqT, LtT, EtsOk}),
    ok.
