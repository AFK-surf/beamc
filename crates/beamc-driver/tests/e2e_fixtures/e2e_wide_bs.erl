-module(e2e_wide_bs).
-export([main/0, exact/1, high_bit/1]).

exact(<<Byte:8, _:16#1_0000_0000_0000_0000>>) -> Byte;
exact(<<Byte:8>>) -> {short, Byte}.

high_bit(<<Byte:8, _:16#80_0000_0000_0000_0000>>) -> Byte;
high_bit(<<Byte:8, _:8>>) -> {short, Byte}.

main() ->
    erlang:display(exact(<<42>>)),
    erlang:display(high_bit(<<43,17>>)).
