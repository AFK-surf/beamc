-module(otp_boot_hello).
-export([main/0]).

%% Run by OTP's standard boot (`init:boot/1`, `start_clean.boot`, `-run otp_boot_hello main`):
%% kernel and stdlib are started, and the terminal driver with its signal handler.
main() ->
    io:format("hello~n"),
    Handlers = try gen_event:which_handlers(erl_signal_server) catch C:R -> {C, R} end,
    io:format("handlers ~p~n", [Handlers]),
    io:format("user_drv ~p~n", [is_pid(whereis(user_drv))]),
    erlang:halt(0).
