-module(otp29_zlib).
-export([main/0]).

main() ->
    Data = <<0, "test payload with test payload and a tail">>,
    Gz = zlib:gzip(Data),
    erlang:display({gzip, zlib:gunzip(Gz)}),
    erlang:display({gzip_members, zlib:gunzip(<<Gz/binary, Gz/binary>>)}),
    erlang:display({raw, zlib:unzip(zlib:zip(Data))}),
    erlang:display({wrapped, zlib:uncompress(zlib:compress(Data))}),
    websocket(Data),
    chunks(binary:copy(Data, 4000)),
    dictionary(Data),
    params().

websocket(Data) ->
    Z = zlib:open(),
    R = zlib:open(),
    ok = zlib:deflateInit(Z, default, deflated, -15, 8, default),
    ok = zlib:inflateInit(R, -15),
    lists:foreach(fun(Payload) ->
        Compressed = iolist_to_binary(zlib:deflate(Z, Payload, sync)),
        Length = byte_size(Compressed) - 4,
        <<Frame:Length/binary, 0, 0, 255, 255>> = Compressed,
        Output = zlib:inflate(R, [Frame, <<0, 0, 255, 255>>]),
        erlang:display({websocket, iolist_to_binary(Output)})
    end, [Data, <<Data/binary, " next">>]),
    try zlib:inflateEnd(R)
    catch error:data_error -> erlang:display({incomplete, data_error})
    end,
    ok = zlib:close(R),
    ok = zlib:close(Z).

chunks(Data) ->
    <<Head:7/binary, Rest/binary>> = zlib:compress(Data),
    R = zlib:open(),
    ok = zlib:inflateInit(R),
    {finished, A} = zlib:safeInflate(R, Head),
    {Status, Output} = zlib:safeInflate(R, Rest),
    Result = iolist_to_binary([A, more(R, Status, Output)]),
    erlang:display({chunks, Status, byte_size(Result), Result =:= Data}),
    ok = zlib:inflateEnd(R),
    ok = zlib:close(R).

more(_, finished, Output) -> Output;
more(R, continue, Output) ->
    {Status, Rest} = zlib:safeInflate(R, []),
    [Output | more(R, Status, Rest)].

dictionary(Data) ->
    Dict = <<"test payload and a tail">>,
    Z = zlib:open(),
    R = zlib:open(),
    ok = zlib:deflateInit(Z),
    Adler = zlib:deflateSetDictionary(Z, Dict),
    Encoded = zlib:deflate(Z, Data, finish),
    ok = zlib:deflateEnd(Z),
    ok = zlib:close(Z),
    ok = zlib:inflateInit(R),
    {need_dictionary, Adler, []} = zlib:safeInflate(R, Encoded),
    ok = zlib:inflateSetDictionary(R, Dict),
    Dict = zlib:inflateGetDictionary(R),
    {finished, Output} = zlib:safeInflate(R, []),
    erlang:display({dictionary, Adler, iolist_to_binary(Output)}),
    ok = zlib:inflateEnd(R),
    ok = zlib:close(R).

params() ->
    Z = zlib:open(),
    ok = zlib:deflateInit(Z, best_speed),
    A = zlib:deflate(Z, <<0, "first">>),
    ok = zlib:deflateParams(Z, best_compression, huffman_only),
    B = zlib:deflate(Z, <<"second">>, finish),
    erlang:display({params, zlib:uncompress([A, B])}),
    ok = zlib:deflateReset(Z),
    ok = zlib:deflateEnd(Z),
    ok = zlib:close(Z).
