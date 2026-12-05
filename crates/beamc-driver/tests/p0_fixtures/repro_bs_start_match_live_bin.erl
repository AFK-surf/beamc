-module(repro_bs_start_match_live_bin).
-export([main/0, main/1, reader_loop/3, direct_same_proc/1]).

main() ->
    main([]).

main(_Args) ->
    A = direct_same_proc(<<"STATE 0 0 000000811c9dc5\n">>),
    erlang:display({a_same_proc, A}),

    Self = self(),
    P2 = spawn(fun() -> reader_loop(dummy_sock, 0, Self) end),
    P2 ! {tcp, dummy_sock, <<"STATE 0 0 000000811c9dc5\n">>},
    P2 ! {tcp_closed, dummy_sock},
    C = receive {fstat, 0, MC} -> MC end,
    erlang:display({c_recv_send, C, byte_size(C)}),

    P3 = spawn(fun() -> reader_loop(dummy_sock, 1, Self) end),
    P3 ! {tcp, dummy_sock, iolist_to_binary(["STATE ", "0 0 000000811c9dc5\n"])},
    P3 ! {tcp_closed, dummy_sock},
    D = receive {fstat, 1, MD} -> MD end,
    erlang:display({d_fresh_send, D, byte_size(D)}).

trim_nl(Bin) ->
    Sz = byte_size(Bin),
    case Sz >= 1 andalso binary:at(Bin, Sz - 1) =:= 10 of
        true -> binary:part(Bin, 0, Sz - 1);
        false -> Bin
    end.

direct_same_proc(Raw) ->
    Line = trim_nl(Raw),
    case Line of
        <<"ACK ", Rest/binary>> -> {ack, Rest};
        <<"STATE ", _/binary>> -> {fstat, Line};
        <<"BYE">> -> fbye;
        _ -> other
    end.

reader_loop(Sock, Fid, Coord) ->
    receive
        {tcp, Sock, Raw} ->
            Line = trim_nl(Raw),
            case Line of
                <<"ACK ", Rest/binary>> ->
                    [_Term, IdxS | _] = binary:split(Rest, <<" ">>, [global]),
                    Coord ! {ack, Fid, binary_to_integer(IdxS)};
                <<"STATE ", _/binary>> ->
                    erlang:display({inside_reader_before_send, Line, byte_size(Line)}),
                    Coord ! {fstat, Fid, Line};
                <<"BYE">> ->
                    Coord ! {fbye, Fid};
                _ ->
                    ok
            end,
            reader_loop(Sock, Fid, Coord);
        {tcp_closed, Sock} ->
            ok
    end.
