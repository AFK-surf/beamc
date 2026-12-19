-module(e2e_apply_long_args).
-export([main/0]).

%% `apply` past the longest arity (APPLY-OTP-DIVERGENCE D2): as OTP 29.1.2
%% (`beam_common.c` `apply`, `apply_fun`), an argument list of 256 to 1023 elements
%% finds no function (`undef`, the first frame `{M, F, Args, []}`), 1024 or more
%% cells do not fit the x registers (`system_limit`, before the tail is looked at),
%% a non-atom `M` is `badarg` before the list is walked, an improper list of fewer
%% cells is `badarg`, a non-fun is `badfun`.
main() ->
    L = fun(N) -> dup(N, []) end,
    [r({mfa, N}, fun() -> erlang:apply(?MODULE, nosuch, L(N)) end)
     || N <- [255, 256, 1023, 1024, 2000]],
    r(nested, fun() -> erlang:apply(erlang, apply, [?MODULE, nosuch, L(300)]) end),
    r(improper, fun() -> erlang:apply(?MODULE, nosuch, [a | b]) end),
    r(improper_1023, fun() -> erlang:apply(?MODULE, nosuch, dup(1023, tail)) end),
    r(improper_2000, fun() -> erlang:apply(?MODULE, nosuch, dup(2000, tail)) end),
    r(fun_improper_2000, fun() -> erlang:apply(fun(X) -> X end, dup(2000, tail)) end),
    r(badmod, fun() -> erlang:apply(1, f, L(2000)) end),
    r(notfun, fun() -> erlang:apply(notfun, L(300)) end),
    r(fun_1024, fun() -> erlang:apply(fun(X) -> X end, L(1024)) end),
    ok.

%% No `lists` module in the test image: a local list builder and length.
dup(0, Acc) -> Acc;
dup(N, Acc) -> dup(N - 1, [0 | Acc]).

len([], N) -> N;
len([_ | T], N) -> len(T, N + 1).

r(Tag, F) ->
    R = try F() of
            V -> {ok, V}
        catch
            error:undef:St ->
                [{M, Fn, A, []} | _] = St,
                {undef, M, Fn, len(A, 0)};
            C:E -> {C, E}
        end,
    erlang:display({Tag, R}).
