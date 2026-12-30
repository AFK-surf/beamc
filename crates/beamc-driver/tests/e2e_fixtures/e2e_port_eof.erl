%% What a port says when its program ends. Expected = OTP 29.1.2: with `exit_status` the program's end comes
%% first, once it has ended, then `eof` if that was asked for too, and the port stays open; with `eof` alone
%% nobody waits for the end.
-module(e2e_port_eof).
-export([main/0]).

main() ->
    process_flag(trap_exit, true),
    [says(C, O) || C <- ["true", "false", "echo hi", "sh -c 'exec 1>&-; sleep 0.2; exit 3'", "sh -c '(sleep 0.2; echo late) & exit 5'"],
                   O <- [[], [eof], [exit_status], [exit_status, eof], [eof, exit_status, in]]],
    erlang:display(done).

says(Command, Options) ->
    P = open_port({spawn, Command}, Options),
    Said = said(P, lists:member(eof, Options)),
    erlang:display({Command, Options, Said, open, erlang:port_info(P, id) =/= undefined}),
    catch port_close(P),
    receive {'EXIT', P, _} -> ok after 0 -> ok end.

%% Up to the last thing the port says, and what it says within 50 ms of that.
said(P, Eof) ->
    receive
        {'EXIT', P, Why} -> [{exit, Why}];
        {P, eof} when Eof -> [eof | receive {P, More} -> [More]; {'EXIT', P, Why} -> [{exit, Why}] after 50 -> [] end];
        {P, What} -> [What | said(P, Eof)]
    end.
