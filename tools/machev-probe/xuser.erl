-module(xuser).
-export([main/0, chars/1]).
%% U-LOAD-USER-ENTRY: a program without OTP's boot, so `user` is beamrt's native I/O server
%% (stdio.rs, every process's group leader); a {put_chars, Enc, M, F, Args} request makes it call xuser:chars/1 through
%% beamrt_call_xentry (stdio::user_entry), the entry xprobe.py checks.
%% U-LOAD-WORLD-MAILBOX: request 0 runs xuser:chars/1 inside the server, which creates an EEP-76
%% priority alias there (alias([priority])) and hands it to us. Then three requests go to the
%% server's pid (the ORD lane) and two more, 4 and 5, to the alias with [priority] (the PRIO lane),
%% all before any is answered. The server takes 4 first (PRIO before ORD), entering xuser:chars/1
%% with 5 (PRIO) and 1, 2, 3 (ORD) queued, then 5, 1, 2, 3; xcheck.py --expect-mbox-order compares
%% the probe's MsgQueue walk order (the tags K) with the order the server takes them and needs both
%% lanes in one walk.
main() ->
    GL = group_leader(),
    Ref0 = request(GL, 0, [self()], []),
    A = receive {prio_alias, Alias} -> Alias after 5000 -> erlang:display(no_alias), halt(2) end,
    erlang:display(reply(Ref0)),
    Refs = [request(GL, K, [], []) || K <- [1, 2, 3]] ++ [request(A, K, [], [priority]) || K <- [4, 5]],
    Replies = [reply(Ref) || Ref <- Refs],
    [erlang:display(R) || R <- Replies],
    ok.

request(To, K, Extra, Opts) ->
    Ref = make_ref(),
    erlang:send(To, {io_request, self(), Ref,
                     {put_chars, unicode, xuser, chars, [list_to_tuple([tag, K, [1, 2, 3], <<"bin">> | Extra])]}}, Opts),
    Ref.

reply(Ref) ->
    receive
        {io_reply, Ref, R} -> {io_reply, R}
    after 5000 -> timeout
    end.

%% request 0 runs in the I/O server: the alias is the server's own
chars({tag, 0, L, B, Client}) -> Client ! {prio_alias, alias([priority])}, line(0, L, B);
chars({tag, K, L, B}) -> line(K, L, B).

line(K, L, B) -> ["user_entry ", integer_to_list(K), " ", integer_to_list(length(L)), " ", B, "\n"].
