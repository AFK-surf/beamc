-module(nif_load_dynamic_caller).
-export([main/0]).

main() ->
    Path = os:getenv("E2E_NIF_PATH"),
    Result = case os:getenv("E2E_NIF_CALL") of
        "mfa" -> e2e_nif:load_mfa(erlang, load_nif, Path);
        "fun" -> e2e_nif:load_fun(fun erlang:load_nif/2, Path);
        "apply" -> e2e_nif:load_apply([Path, 0])
    end,
    case Result of
        ok -> erlang:display(e2e_nif:add(40, 2));
        Error -> erlang:display(Error)
    end.
