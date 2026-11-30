%% beamc CLBG harness stdin server (NOT upstream code). beamrt has no stdin I/O server or
%% `{fd, 0, 1}` port yet, so a registered process owns a `/bin/cat /proc/<pid>/fd/0` port
%% (Linux) and serves `io:get_line/1,2` and `file:read(standard_io, N)` with OTP's
%% semantics (list mode by default, binary after `io:setopts([binary])`; lines keep their
%% trailing "\n"; `eof` at end of input).
-module(clbg_stdin).
-export([get_line/0, read/1, setopts/1]).

get_line() -> call(get_line).
read(N) -> call({read, N}).
setopts(Opts) -> call({setopts, Opts}).

call(Req) ->
    Pid = server(),
    Ref = make_ref(),
    Pid ! {Req, self(), Ref},
    receive {Ref, R} -> R end.

server() ->
    case whereis(clbg_stdin) of
        undefined ->
            Self = self(),
            Pid = spawn(fun() -> init(Self) end),
            receive {clbg_stdin_up, Pid} -> Pid end;
        Pid -> Pid
    end.

init(Parent) ->
    register(clbg_stdin, self()),
    Port = open_port({spawn_executable, "/bin/cat"},
                     [{args, ["/proc/" ++ os:getpid() ++ "/fd/0"]}, binary, stream, eof, in]),
    Parent ! {clbg_stdin_up, self()},
    loop(Port, <<>>, false, list).

loop(Port, Buf, Eof, Mode) ->
    receive
        {{setopts, Opts}, From, Ref} ->
            M = case lists:member(binary, Opts) of true -> binary; false -> Mode end,
            From ! {Ref, ok},
            loop(Port, Buf, Eof, M);
        {get_line, From, Ref} = Req ->
            case binary:match(Buf, <<"\n">>) of
                {Pos, 1} ->
                    <<Line:(Pos + 1)/binary, Rest/binary>> = Buf,
                    From ! {Ref, out(Line, Mode)},
                    loop(Port, Rest, Eof, Mode);
                nomatch when Eof, Buf =:= <<>> ->
                    From ! {Ref, eof},
                    loop(Port, Buf, Eof, Mode);
                nomatch when Eof ->
                    From ! {Ref, out(Buf, Mode)},
                    loop(Port, <<>>, Eof, Mode);
                nomatch ->
                    {Buf1, Eof1} = fill(Port, Buf),
                    self() ! Req,
                    loop(Port, Buf1, Eof1, Mode)
            end;
        {{read, N}, From, Ref} = Req ->
            if
                byte_size(Buf) >= N ->
                    <<Chunk:N/binary, Rest/binary>> = Buf,
                    From ! {Ref, {ok, out(Chunk, Mode)}},
                    loop(Port, Rest, Eof, Mode);
                Eof, Buf =:= <<>> ->
                    From ! {Ref, eof},
                    loop(Port, Buf, Eof, Mode);
                Eof ->
                    From ! {Ref, {ok, out(Buf, Mode)}},
                    loop(Port, <<>>, Eof, Mode);
                true ->
                    {Buf1, Eof1} = fill(Port, Buf),
                    self() ! Req,
                    loop(Port, Buf1, Eof1, Mode)
            end
    end.

fill(Port, Buf) ->
    receive
        {Port, {data, D}} -> {<<Buf/binary, D/binary>>, false};
        {Port, eof} -> {Buf, true}
    end.

out(B, binary) -> B;
out(B, list) -> binary_to_list(B).
