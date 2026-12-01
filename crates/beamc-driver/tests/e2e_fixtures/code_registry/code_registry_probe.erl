-module(code_registry_probe).
-export([main/0]).
-on_load(boot/0).

boot() ->
    {error,bad_name} = code:priv_dir(missing_fixture_app),
    false = code:purge(?MODULE),
    ok.

main() ->
    false = erlang:is_builtin(code, priv_dir, 1),
    true = erlang:is_builtin(lists, reverse, 2),
    linked = code:fixture_export(),
    {error,bad_name} = apply(code, priv_dir, [missing_fixture_app]),
    erlang:display(ok).
