-module(nif_load_caller).
-export([main/0]).

main() ->
    Path = os:getenv("E2E_NIF_PATH"),
    ok = e2e_nif:load(Path),
    erlang:display(e2e_nif:add(40, 2)).
