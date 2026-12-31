%% Track 7B: `sbx@config` of the l4h-sandbox control plane: its closures capture more than
%% 16 values (F2), so it compiles once `mach.rs` stores x registers >= 16 through
%% `ProcessCtx.x_extra` (`beamrt_ensure_x_extra`). Expected output = OTP 29.1.2 `erl`.
-module(e2e_l4h_f2).
-export([main/0]).

main() ->
    %% sbx@config pure parsers (gleam@int, gleam@result, gleam@list).
    erlang:display('sbx@config':parse_sizes(<<"large=8/32768/200, xlarge=16/65536/400">>, 80)),
    erlang:display('sbx@config':parse_sizes(<<"large=8/32768/200,large=1/2/3">>, 80)),
    erlang:display('sbx@config':parse_sizes(<<"Large=8/x/200">>, 80)),
    erlang:display('sbx@config':parse_sizes(<<"  ">>, 80)),
    erlang:display('sbx@config':parse_allowed_ids(<<"12, 345,6789">>)),
    erlang:display('sbx@config':parse_allowed_ids(<<"12,-3">>)),
    erlang:display([ 'sbx@config':size_name(N) || N <- [<<"m">>, <<"m-2">>, <<"2m">>, <<"">>] ]),
    done.
