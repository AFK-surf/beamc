%% beamc CLBG harness shim for OTP's `rpc` (NOT upstream code): `rpc:pmap/3` on the local
%% node, with OTP's semantics (one process per element, results in list order). OTP's own
%% `rpc:pmap/3` goes through `erpc` and the `rex` server of the kernel application, which a
%% standalone beamc executable does not start.
-module(rpc).
-export([pmap/3]).

pmap({M, F}, Extra, List) ->
    Self = self(),
    Refs = [begin
                Ref = make_ref(),
                spawn(fun() -> Self ! {Ref, apply(M, F, [X | Extra])} end),
                Ref
            end || X <- List],
    [receive {Ref, R} -> R end || Ref <- Refs].
