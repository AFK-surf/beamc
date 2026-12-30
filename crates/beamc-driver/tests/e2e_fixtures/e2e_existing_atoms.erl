%% The atoms a program may take to be there: those the emulator always has, asked for as text, so that the
%% module itself does not bring them. Expected = OTP 29.1.2.
-module(e2e_existing_atoms).
-export([main/0]).

main() ->
    [erlang:display({N, list(N), binary(N), latin1(N), external(N)}) || N <- names()],
    erlang:display(done).

list(N) -> there(N, fun() -> list_to_existing_atom(N) end).
binary(N) -> there(N, fun() -> binary_to_existing_atom(list_to_binary(N)) end).
latin1(N) -> there(N, fun() -> binary_to_existing_atom(list_to_binary(N), latin1) end).
%% SMALL_ATOM_UTF8_EXT
external(N) -> there(N, fun() -> binary_to_term(<<131, 119, (length(N)), (list_to_binary(N))/binary>>, [safe]) end).

there(N, F) -> try atom_to_list(F()) =:= N catch error:badarg -> badarg end.

names() ->
    ["noproc", "DOWN", "process", "badsig", "noconnection", "timeout", "flush", "nosuspend", "heap_size",
     "message_queue_len", "trap_exit", "links", "monitors", "registered_name", "current_function", "shutdown",
     "microsecond", "native", "ordered_set", "read_concurrency", "heir", "used", "compressed", "exit_status",
     "eof", "stderr_to_stdout", "nonode@nohost", "$end_of_table", "ETS-TRANSFER", "", "=:=", "garbage_collect",
     "send_after", "GET", "Host", "Proxy-Authenticate", "tcp_closed", "Get", "zz_nobody_has_this", "noprocc", "nopro", "eof\n"].
