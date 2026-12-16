-module(e2e_user_io_stack).
-export([main/0, deep/1]).

%% R-GROW for the portable service: the `user` I/O server is a Rust-native process that runs
%% compiled code for `{put_chars, Encoding, M, F, A}` (`stdio.rs`, `call_xentry`). `deep/1`
%% recurses past its 64 MiB stack reservation there: the server ends with `system_limit`
%% (it used to run its frames off the reservation), and the instance continues.
main() ->
    GL = group_leader(),
    Mon = erlang:monitor(process, GL),
    Ref = make_ref(),
    GL ! {io_request, self(), Ref, {put_chars, unicode, ?MODULE, deep, [1 bsl 40]}},
    R = receive
            {io_reply, Ref, Reply} -> {reply, Reply};
            {'DOWN', Mon, process, _, Reason} -> {down, Reason}
        after 60000 -> timeout
        end,
    erlang:display(R),
    erlang:display(after_io).

deep(0) -> [];
deep(N) -> [$a | deep(N - 1)].
