-module(sfrows).
-export([main/0, loop/2, id/1, csr_caller/2, csr_callee/2]).
-compile(nowarn_deprecated_catch).
%% Exercises the five MachEv rows: yield (a long loop), raise (throw / error / exit caught),
%% applyMfaPacked (erlang:apply to a BIF and to an export), bifDirect, grow (deep recursion).
%% C9 (the result is a FullRepr): module_info/0 (erlang:get_module_info/1, a list holding
%% {md5, <<...>>}, a binary inside a cell), the md5 alone (a binary at the top), and the same
%% through erlang:apply.
%% C10 (R-GC-CSR): csr_caller keeps boxed terms live across a call to csr_callee, which keeps its
%% own terms live across collections (allocation pressure: a minor collection moves the caller's
%% young terms), so a caller root sits in a CSR the callee saved, and the collection moves it.
main() ->
    N = loop(3000000, 0),
    T = (catch throw(sf_throw)),
    E = (catch erlang:error(sf_error)),
    X = (catch exit(sf_exit)),
    A = erlang:apply(erlang, element, [1, {a, b}]),
    L = erlang:apply(?MODULE, loop, [10, 0]),
    D = depth(20000),
    M = (catch begin {ok, _} = id(error) end),
    C = (catch case id(zz) of yy -> 1 end),
    F = (catch fc(id(nope))),
    MI = length(?MODULE:module_info()),
    MD = byte_size(erlang:get_module_info(?MODULE, md5)),
    MA = length(erlang:apply(erlang, get_module_info, [?MODULE])),
    G = csr_caller(id(7), 40),
    erlang:display({N, T, element(1, E), X, A, L, D, element(1, M), element(1, C), element(1, F), MI, MD, MA, G}),
    ok.
loop(0, Acc) -> Acc;
loop(N, Acc) -> loop(N - 1, Acc + 1).
id(X) -> X.
fc(yes) -> 1.
depth(0) -> 0;
depth(N) -> 1 + depth(N - 1).
csr_caller(_, 0) -> ok;
csr_caller(X, K) ->
    A = {X, [X, K]}, B = [A, {K}], C = {B, A, X},
    R = csr_callee(X, K),
    case {A, B, C, R} of
        {{X, [X, K]}, [{X, [X, K]}, {K}], {_, _, X}, {r, _, _}} -> csr_caller(X, K - 1);
        Other -> {csr_mismatch, Other}
    end.
csr_callee(X, K) ->
    P = {X, K}, Q = [P, P],
    S = length(mk(30000 + K, [])),
    {r, {P, Q}, S}.
mk(0, Acc) -> Acc;
mk(N, Acc) -> mk(N - 1, [N | Acc]).
