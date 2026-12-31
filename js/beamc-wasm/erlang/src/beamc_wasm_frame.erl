%% Frame protocol v1 for beamc Wasm host ports. One port packet is one frame. Byte 0 is the
%% op: 16#00-16#7F flow from guest to host and 16#80-16#FF from host to guest. Integers are
%% unsigned big-endian. str = <<Len:32, Bytes/binary>>, strs = <<N:16, str * N>> and
%% kv = <<N:32, (str, str) * N>>, ordered and with repeated keys allowed. The JavaScript side
%% is @beamc/wasm/protocol, and test/vectors.json pins both byte for byte.
-module(beamc_wasm_frame).

-export([u8/1, u16/1, u32/1, str/1, strs/1, kv/1]).
-export([decode_u8/1, decode_u16/1, decode_u32/1, decode_str/1, decode_strs/1, decode_kv/1]).
-export([encode/1, decode/2]).
-export([credit/1, decode_credit/1, decode_error/1]).

-export_type([field/0, field_type/0]).

-define(OP_CREDIT_TO_HOST, 16#0F).
-define(OP_CREDIT_TO_GUEST, 16#8F).
-define(OP_ERROR, 16#FF).

-type field() :: {u8, 0..16#FF}
               | {u16, 0..16#FFFF}
               | {u32, 0..16#FFFFFFFF}
               | {str, iodata()}
               | {strs, [iodata()]}
               | {kv, [{iodata(), iodata()}]}
               | {rest, iodata()}.
-type field_type() :: u8 | u16 | u32 | str | strs | kv | rest.

%% ---- encoding ---------------------------------------------------------------------

-spec u8(0..16#FF) -> binary().
u8(V) when is_integer(V), V >= 0, V =< 16#FF -> <<V:8>>.

-spec u16(0..16#FFFF) -> binary().
u16(V) when is_integer(V), V >= 0, V =< 16#FFFF -> <<V:16>>.

-spec u32(0..16#FFFFFFFF) -> binary().
u32(V) when is_integer(V), V >= 0, V =< 16#FFFFFFFF -> <<V:32>>.

%% A str field from UTF-8 bytes as iodata.
-spec str(iodata()) -> binary().
str(S) ->
    B = iolist_to_binary(S),
    Size = byte_size(B),
    Size =< 16#FFFFFFFF orelse error(badarg),
    <<Size:32, B/binary>>.

-spec strs([iodata()]) -> binary().
strs(L) when length(L) =< 16#FFFF ->
    iolist_to_binary([<<(length(L)):16>> | [str(S) || S <- L]]).

-spec kv([{iodata(), iodata()}]) -> binary().
kv(L) when length(L) =< 16#FFFFFFFF ->
    iolist_to_binary([<<(length(L)):32>> | [[str(K), str(V)] || {K, V} <- L]]).

%% Encodes a frame from typed fields, such as [{u8, 1}, {u32, Window}, {str, Method}, {rest, Args}].
-spec encode([field()]) -> binary().
encode(Fields) ->
    iolist_to_binary([field(F) || F <- Fields]).

field({u8, V}) -> u8(V);
field({u16, V}) -> u16(V);
field({u32, V}) -> u32(V);
field({str, V}) -> str(V);
field({strs, V}) -> strs(V);
field({kv, V}) -> kv(V);
field({rest, V}) -> iolist_to_binary(V).

%% <<Op, Bytes:32>> granting the host more bytes of guest data.
-spec credit(0..16#FFFFFFFF) -> binary().
credit(Bytes) -> <<?OP_CREDIT_TO_HOST, Bytes:32>>.

%% ---- decoding ---------------------------------------------------------------------
%% Each decode_* returns {Value, Rest}. Malformed input raises error:badarg.

-spec decode_u8(binary()) -> {0..16#FF, binary()}.
decode_u8(<<V:8, R/binary>>) -> {V, R};
decode_u8(_) -> error(badarg).

-spec decode_u16(binary()) -> {0..16#FFFF, binary()}.
decode_u16(<<V:16, R/binary>>) -> {V, R};
decode_u16(_) -> error(badarg).

-spec decode_u32(binary()) -> {0..16#FFFFFFFF, binary()}.
decode_u32(<<V:32, R/binary>>) -> {V, R};
decode_u32(_) -> error(badarg).

%% The str bytes as a sub-binary, without copying.
-spec decode_str(binary()) -> {binary(), binary()}.
decode_str(<<L:32, S:L/binary, R/binary>>) -> {S, R};
decode_str(_) -> error(badarg).

-spec decode_strs(binary()) -> {[binary()], binary()}.
decode_strs(<<N:16, R/binary>>) -> strs(N, R, []);
decode_strs(_) -> error(badarg).

strs(0, R, A) -> {lists:reverse(A), R};
strs(N, R0, A) ->
    {S, R1} = decode_str(R0),
    strs(N - 1, R1, [S | A]).

-spec decode_kv(binary()) -> {[{binary(), binary()}], binary()}.
decode_kv(<<N:32, R/binary>>) -> kv(N, R, []);
decode_kv(_) -> error(badarg).

kv(0, R, A) -> {lists:reverse(A), R};
kv(N, R0, A) ->
    {K, R1} = decode_str(R0),
    {V, R2} = decode_str(R1),
    kv(N - 1, R2, [{K, V} | A]).

%% Decodes a whole frame by field types. Every byte must be consumed: end a frame with
%% `rest` to accept trailing data.
-spec decode([field_type()], binary()) -> {ok, [term()]} | {error, badframe}.
decode(Types, Bin) ->
    try decode(Types, Bin, []) of
        {Values, <<>>} -> {ok, Values};
        {_, _} -> {error, badframe}
    catch
        error:badarg -> {error, badframe}
    end.

decode([], R, A) -> {lists:reverse(A), R};
decode([rest | Types], R, A) -> decode(Types, <<>>, [R | A]);
decode([Type | Types], R0, A) ->
    {V, R1} = case Type of
                  u8 -> decode_u8(R0);
                  u16 -> decode_u16(R0);
                  u32 -> decode_u32(R0);
                  str -> decode_str(R0);
                  strs -> decode_strs(R0);
                  kv -> decode_kv(R0);
                  _ -> error(badarg)
              end,
    decode(Types, R1, [V | A]).

%% <<16#8F, Bytes:32>> from the host.
-spec decode_credit(binary()) -> {ok, non_neg_integer()} | {error, badframe}.
decode_credit(<<?OP_CREDIT_TO_GUEST, Bytes:32>>) -> {ok, Bytes};
decode_credit(_) -> {error, badframe}.

%% The body of an ERROR frame after its op byte: {Reason, Message}, both binaries. The reason
%% stays a binary so host input never creates atoms.
-spec decode_error(binary()) -> {binary(), binary()}.
decode_error(Body) ->
    case decode([str, str], Body) of
        {ok, [Reason, Message]} -> {Reason, Message};
        {error, badframe} -> {<<"eio">>, <<"malformed error frame">>}
    end.
