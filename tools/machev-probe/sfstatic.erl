%% C31 (U-RT-SEPARATED, `RowSat`'s BinsInMem / BinsSeparated with a `BlobOwner::Static` binary): run.sh
%% links this module with OTP's prim_file.beam and embeds a 4096-byte file in its priv directory
%% (`beamc --embed sfstatic/priv=`); prim_file:read_file/1 answers it with a binary over the
%% executable's own bytes (prim_file.rs static_binary, over HEAP_BIN_LIMIT), which stays reachable
%% across the probed calls below (erlang:apply/3 of builtins, a loop that yields). A program of its
%% own: sfrows stays one module (C16 / C17 read its local fun table).
-module(sfstatic).
-export([main/0, loop/2]).

main() ->
    {ok, B} = prim_file:read_file(code:priv_dir(sfstatic) ++ "/static/big.bin"),
    N = erlang:apply(erlang, byte_size, [B]),
    L = loop(id(20000), 0),
    P = erlang:apply(erlang, binary_part, [B, 0, 4]),
    erlang:display({sfstatic, N, L, P, erlang:crc32(B)}).

loop(0, Acc) -> Acc;
loop(N, Acc) -> loop(N - 1, Acc + 1).

id(X) -> X.
