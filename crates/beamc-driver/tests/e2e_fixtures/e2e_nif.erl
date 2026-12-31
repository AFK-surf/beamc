-module(e2e_nif).
-export([main/0, load/1, add/2, reverse_bin/1, describe/1, notify/1, boom/0]).
-export([load_mfa/3, load_fun/2, load_apply/1]).
-nifs([add/2, reverse_bin/1, describe/1, notify/1, boom/0]).

add(_A, _B) -> erlang:nif_error(not_loaded).
reverse_bin(_B) -> erlang:nif_error(not_loaded).
describe(_L) -> erlang:nif_error(not_loaded).
notify(_T) -> erlang:nif_error(not_loaded).
boom() -> erlang:nif_error(not_loaded).

load(Path) ->
    case erlang:load_nif(Path, 0) of
        {error, {reload, _}} -> ok;
        Result -> Result
    end.

load_mfa(Module, Function, Path) ->
    Module:Function(Path, 0).

load_fun(Load, Path) ->
    Load(Path, 0).

load_apply(Args) ->
    erlang:apply(erlang, load_nif, Args).

main() ->
    Path = os:getenv("E2E_NIF_PATH"),
    %% Resolve the module at run time so every NIF call goes through the dynamic-call
    %% resolver (the AOT-compiled local stubs keep their Erlang bodies).
    self() ! {module, ?MODULE},
    M = receive {module, Mod} -> Mod end,
    erlang:display(erlang:load_nif(Path, 0)),
    erlang:display(M:add(40000000000, 2)),
    erlang:display(M:reverse_bin(<<"hello">>)),
    {described, Len, Info} = M:describe([1, 2, 3, 4]),
    erlang:display({described, Len, maps:get(sum, Info), maps:get(loads, Info), map_size(Info)}),
    erlang:display(M:notify({hello, [1, 2]})),
    erlang:display(receive {from_nif, X} -> {got, X} after 1000 -> timeout end),
    erlang:display(try M:boom() catch error:R -> {caught, R} end),
    self() ! {fn, fun e2e_nif:add/2},
    Add = receive {fn, F} -> F end,
    erlang:display(Add(1, 2)),
    erlang:display(try M:add(a, 1) catch error:R2 -> {caught, R2} end),
    {error, {Reason, _Text}} = erlang:load_nif(Path, 0),
    erlang:display(Reason),
    done.
