-module(e2e_bs_ensure_at_least).
-export([
    main/0,
    hdr1_31_bin/1,
    hdr_batch/1,
    unit1/1,
    unit2/1,
    unit4/1,
    unit16/1,
    unit32/1,
    zero_bits_u8/1,
    iterator_next/2
]).

-record(iter, {next_offset, num_left, data_left, data_cache, next_record_pos, src}).

%% 1 bit tag + 31 bit len + byte-aligned tail => ensure_at_least(31, 8).
hdr1_31_bin(<<0:1, Len:31/unsigned, Rest/binary>>) -> {ok, Len, byte_size(Rest)};
hdr1_31_bin(_) -> no_match.

%% 1 bit tag + 87 bit header + byte-aligned tail => ensure_at_least(87, 8).
hdr_batch(<<1:1, Comp:3/unsigned, _:4/unsigned, Num:16/unsigned,
            Uncomp:32/unsigned, Len:32/unsigned, Rest/binary>>) ->
    {batch, Comp, Num, Uncomp, Len, byte_size(Rest)};
hdr_batch(_) -> no_match.

%% unit = 1 (bitstring tail): after 1 bit, ensure_at_least(5, 1).
unit1(<<1:1, X:5/unsigned, Rest/bitstring>>) -> {u1, X, bit_size(Rest)};
unit1(_) -> no_match.

%% unit = 2: after 1 bit, ensure_at_least(3, 2).
unit2(<<1:1, X:3/unsigned, Rest/binary-unit:2>>) -> {u2, X, bit_size(Rest)};
unit2(_) -> no_match.

%% unit = 4: after 1 bit, ensure_at_least(5, 4).
unit4(<<1:1, X:5/unsigned, Rest/binary-unit:4>>) -> {u4, X, bit_size(Rest)};
unit4(_) -> no_match.

%% unit = 16: after 1 bit, ensure_at_least(7, 16).
unit16(<<1:1, X:7/unsigned, Rest/binary-unit:16>>) -> {u16, X, bit_size(Rest)};
unit16(_) -> no_match.

%% unit = 32: after 3 bits, ensure_at_least(5, 32).
unit32(<<1:3, X:5/unsigned, Rest/binary-unit:32>>) -> {u32, X, bit_size(Rest)};
unit32(_) -> no_match.

%% bits == 0 with unit == 8: after 1 bit, ensure_at_least(0, 8).
zero_bits_u8(<<0:1, Rest/binary>>) -> {z8, byte_size(Rest)};
zero_bits_u8(_) -> no_match.

%% Stream-style iterator loop matching 4-byte record header and 11-byte batch header.
read_ahead(Size, Src) ->
    case erlang:get(last_req) of
        Size -> erlang:throw({repeated_request, Size});
        _ ->
            erlang:put(last_req, Size),
            {binary:part(Src, 0, Size), Src}
    end.

iterator_next(#iter{num_left = 0}, _Hint) ->
    end_of_chunk;
iterator_next(#iter{next_offset = Off, num_left = Num, data_left = Left,
                    data_cache = <<0:1, Len:31/unsigned, Rem0/binary>>,
                    next_record_pos = Pos0, src = Src} = I0, Hint) ->
    case Rem0 of
        <<Record:Len/binary, Rem/binary>> ->
            {{Off, byte_size(Record)},
             I0#iter{next_offset = Off + 1, num_left = Num - 1,
                     data_left = Left - (Len + 4), data_cache = Rem,
                     next_record_pos = Pos0 + 4 + Len}};
        _ ->
            {Data, Src1} = read_ahead(Len + 4, Src),
            iterator_next(I0#iter{src = Src1, data_cache = Data}, Hint)
    end;
iterator_next(#iter{next_offset = Off, num_left = Num, data_left = Left,
                    data_cache = <<1:1, Comp:3/unsigned, _:4/unsigned,
                                   NumRecs:16/unsigned, Uncomp:32/unsigned,
                                   Len:32/unsigned, Rem0/binary>>,
                    next_record_pos = Pos, src = Src} = I0, Hint) ->
    case Rem0 of
        <<Data:Len/binary, Rem/binary>> ->
            {{Off, {batch, NumRecs, Comp, Uncomp, byte_size(Data)}},
             I0#iter{next_offset = Off + NumRecs, num_left = Num - 1,
                     data_left = Left - (Len + 11), data_cache = Rem,
                     next_record_pos = Pos + 11 + Len}};
        _ ->
            {Data, Src1} = read_ahead(Len + 11, Src),
            iterator_next(I0#iter{src = Src1, data_cache = Data}, Hint)
    end;
iterator_next(#iter{data_left = Left, src = Src} = I0, Hint) ->
    {Data, Src1} = read_ahead(min(11, Left), Src),
    iterator_next(I0#iter{src = Src1, data_cache = Data}, Hint).

main() ->
    %% Non-unit-multiple bits: ensure_at_least(31, 8)
    erlang:display({h31_4b, hdr1_31_bin(<<0:1, 111:31>>)}),
    erlang:display({h31_11b, hdr1_31_bin(<<0:1, 111:31, 1, 2, 3, 4, 5, 6, 7>>)}),
    erlang:display({h31_short_3b, hdr1_31_bin(<<0:1, 111:23>>)}),
    erlang:display({h31_rem_eq_bits_minus_1, hdr1_31_bin(<<0:1, 111:30>>)}),
    erlang:display({h31_rem_eq_bits_plus_1, hdr1_31_bin(<<0:1, 111:31, 1:1>>)}),
    erlang:display({h31_rem_eq_bits_plus_7, hdr1_31_bin(<<0:1, 111:31, 0:7>>)}),
    erlang:display({h31_rem_eq_bits_plus_8, hdr1_31_bin(<<0:1, 111:31, 99:8>>)}),
    erlang:display({h31_wrong_tag, hdr1_31_bin(<<1:1, 111:31>>)}),

    %% Sub-binary with non-zero bit/byte offset
    <<_:13, SubUnaligned/bitstring>> = <<16#1FFF:13, 0:1, 2025:31, 10, 20, 30>>,
    erlang:display({h31_sub_unaligned, hdr1_31_bin(SubUnaligned)}),
    Big = <<9, 8, 7, 0:1, 555:31, 1, 2, 3, 4>>,
    erlang:display({h31_sub_part, hdr1_31_bin(binary:part(Big, 3, 8))}),

    %% 11-byte batch header: ensure_at_least(87, 8)
    erlang:display({batch_11b, hdr_batch(<<1:1, 2:3, 0:4, 5:16, 100:32, 64:32>>)}),
    erlang:display({batch_15b, hdr_batch(<<1:1, 2:3, 0:4, 5:16, 100:32, 64:32, 1, 2, 3, 4>>)}),
    erlang:display({batch_10b, hdr_batch(<<1:1, 2:3, 0:4, 5:16, 100:32, 64:24>>)}),
    erlang:display({batch_unaligned, hdr_batch(<<1:1, 2:3, 0:4, 5:16, 100:32, 64:32, 5:3>>)}),

    %% unit = 1, 2, 4, 16, 32 boundaries
    erlang:display({u1_eq, unit1(<<1:1, 19:5>>)}),
    erlang:display({u1_plus1, unit1(<<1:1, 19:5, 1:1>>)}),
    erlang:display({u1_short, unit1(<<1:1, 19:4>>)}),

    erlang:display({u2_eq, unit2(<<1:1, 5:3>>)}),
    erlang:display({u2_bad, unit2(<<1:1, 5:3, 1:1>>)}),
    erlang:display({u2_ok, unit2(<<1:1, 5:3, 3:2>>)}),
    erlang:display({u2_short, unit2(<<1:1, 5:2>>)}),

    erlang:display({u4_eq, unit4(<<1:1, 21:5>>)}),
    erlang:display({u4_bad, unit4(<<1:1, 21:5, 7:3>>)}),
    erlang:display({u4_ok, unit4(<<1:1, 21:5, 9:4>>)}),
    erlang:display({u4_short, unit4(<<1:1, 21:4>>)}),

    erlang:display({u16_eq, unit16(<<1:1, 77:7>>)}),
    erlang:display({u16_bad8, unit16(<<1:1, 77:7, 1:8>>)}),
    erlang:display({u16_bad15, unit16(<<1:1, 77:7, 1:15>>)}),
    erlang:display({u16_ok, unit16(<<1:1, 77:7, 16#ABCD:16>>)}),
    erlang:display({u16_short, unit16(<<1:1, 77:6>>)}),

    erlang:display({u32_eq, unit32(<<1:3, 17:5>>)}),
    erlang:display({u32_bad31, unit32(<<1:3, 17:5, 1:31>>)}),
    erlang:display({u32_ok, unit32(<<1:3, 17:5, 16#DEADBEEF:32>>)}),
    erlang:display({u32_short, unit32(<<1:3, 17:4>>)}),

    %% bits == 0, unit == 8
    erlang:display({z8_eq0, zero_bits_u8(<<0:1>>)}),
    erlang:display({z8_bad7, zero_bits_u8(<<0:1, 0:7>>)}),
    erlang:display({z8_ok8, zero_bits_u8(<<0:1, 42:8>>)}),

    %% Stream iterator 4-byte and 11-byte cache progression
    Bytes = <<0, 0, 0, 111, 0, 83, 112, 192, 6, 5, 65, 0:832>>,
    Base = #iter{next_offset = 0, num_left = 1, data_left = 115,
                 data_cache = binary:part(Bytes, 0, 4), next_record_pos = 56, src = Bytes},
    erlang:erase(last_req),
    {R4, _} = iterator_next(Base, 1),
    erlang:display({iter_4b, R4, erlang:get(last_req)}),
    erlang:erase(last_req),
    {R11, _} = iterator_next(Base#iter{data_cache = binary:part(Bytes, 0, 11)}, 1),
    erlang:display({iter_11b, R11, erlang:get(last_req)}),
    ok.
