%% Runs every exported *_test/0 of gleam_crypto's own test module (gleam_crypto/test) without
%% eunit, for scripts/test-beamc-wasm-crypto.py.
-module(gleam_crypto_runner).
-export([main/0]).

main() ->
    Tests = lists:sort([F || {F, 0} <- 'gleam@crypto_test':module_info(exports),
                             lists:suffix("_test", atom_to_list(F))]),
    case [{F, Class, Reason} || F <- Tests, {Class, Reason} <- [run(F)], Class =/= ok] of
        [] ->
            erlang:display_string(stdout, iolist_to_binary(["ok ", integer_to_list(length(Tests)), " tests\n"]));
        Failed ->
            [erlang:display(Failure) || Failure <- Failed],
            erlang:halt(1)
    end.

run(F) ->
    try 'gleam@crypto_test':F() of
        _ -> {ok, F}
    catch
        Class:Reason -> {Class, Reason}
    end.
