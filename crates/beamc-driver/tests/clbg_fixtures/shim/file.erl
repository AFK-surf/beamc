%% beamc CLBG harness shim for OTP's `file` (NOT upstream code): only `file:read/2` on
%% `standard_io`, served by `clbg_stdin` (see io.erl in this directory for why).
-module(file).
-export([read/2]).

read(standard_io, N) -> clbg_stdin:read(N).
