-module(xuser).
-export([main/0, chars/1]).
%% U-LOAD-USER-ENTRY: a program without OTP's boot, so `user` is beamrt's native I/O server
%% (stdio.rs, every process's group leader); a {put_chars, Enc, M, F, Args} request makes it call xuser:chars/1 through
%% beamrt_call_xentry (stdio::user_entry), the entry xprobe.py checks.
main() ->
    Ref = make_ref(),
    group_leader() ! {io_request, self(), Ref, {put_chars, unicode, xuser, chars, [{tag, [1, 2, 3], <<"bin">>}]}},
    receive
        {io_reply, Ref, R} -> erlang:display({io_reply, R})
    after 5000 -> erlang:display(timeout)
    end.

chars({tag, L, B}) -> ["user_entry ", integer_to_list(length(L)), " ", B, "\n"].
