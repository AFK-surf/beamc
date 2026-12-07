-module(otp29_inet).
-export([main/0]).

%% Interface requests of the inet driver (inet:getiflist/0, inet:ifget/2; cowboy's
%% get_loopback_mtu reads the loopback MTU this way).
main() ->
    {ok, S} = prim_inet:open(udp, inet, dgram),
    {ok, Names} = prim_inet:getiflist(S),
    erlang:display({loopback_listed, lists:member("lo", Names)}),
    erlang:display({ifget_lo, prim_inet:ifget(S, "lo", [addr, mtu, flags, netmask, broadaddr, hwaddr])}),
    erlang:display({ifget_atom_name, prim_inet:ifget(S, lo, [mtu])}),
    erlang:display({ifget_missing, prim_inet:ifget(S, "nonexistent0", [mtu, addr])}),
    erlang:display({ifget_bad_option, prim_inet:ifget(S, "lo", [bogus])}),
    prim_inet:close(S).
