%% beamc CLBG harness shim for OTP's `io` (NOT upstream code).
%%
%% beamrt has no group leader / `user` I/O server yet, so OTP's real `io` module cannot
%% reach stdout or stdin. This module replaces `io` in the closed world of the CLBG test
%% executables: formatting goes through OTP 29's real, unmodified `io_lib` /
%% `io_lib_format` (compiled by beamc), output through `erlang:display_string/2`, and
%% input through `clbg_stdin` (a `cat` port on this OS process's stdin). The benchmark
%% `.beam` files themselves stay byte-for-byte what OTP 29 `erlc` produced.
-module(io).
-export([format/1, format/2, format/3, fwrite/1, fwrite/2, fwrite/3,
         put_chars/1, put_chars/2, nl/0, nl/1,
         get_line/1, get_line/2, setopts/1, setopts/2]).

format(Fmt) -> format(standard_io, Fmt, []).
format(Fmt, Args) -> format(standard_io, Fmt, Args).
format(Dev, Fmt, Args) -> put_chars(Dev, io_lib:format(Fmt, Args)).

fwrite(Fmt) -> format(Fmt).
fwrite(Fmt, Args) -> format(Fmt, Args).
fwrite(Dev, Fmt, Args) -> format(Dev, Fmt, Args).

nl() -> put_chars("\n").
nl(Dev) -> put_chars(Dev, "\n").

put_chars(Chars) -> put_chars(standard_io, Chars).
put_chars(standard_io, Chars) ->
    erlang:display_string(stdout, erlang:iolist_to_binary(Chars)),
    ok;
put_chars(standard_error, Chars) ->
    erlang:display_string(stderr, erlang:iolist_to_binary(Chars)),
    ok.

get_line(_Prompt) -> clbg_stdin:get_line().
get_line(standard_io, _Prompt) -> clbg_stdin:get_line().

setopts(Opts) -> setopts(standard_io, Opts).
setopts(standard_io, Opts) -> clbg_stdin:setopts(Opts).
