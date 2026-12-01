-module(tty_dispatch_probe).
-export([main/0]).

main() ->
    false = erlang:is_builtin(prim_tty, isatty, 1),
    %% The test captures stdout through a pipe.
    false = prim_tty:isatty(stdout),
    erlang:display(ok).
