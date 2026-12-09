-module(wasm_float_chain).
-export([main/0]).

%% Checked float operations whose results are tested together. Each case
%% makes a different operation of a chain overflow first, including an
%% infinity that a later operation turns finite again. The badarith reason,
%% its line and the stack trace match native code, with and without a try in
%% the function that raises.
main() ->
    %% No overflow; A overflows and C = 1 / A is finite again; B, C, D or E
    %% overflows first; C divides by zero.
    Cases = [{1.0, 2.0, 3.0}, {1.0e200, 2.0, 3.0}, {1.0e150, 1.0e-100, 1.0},
             {1.0e-160, 1.0, 1.0}, {1.0, 2.0, 1.0e200}, {1.0e-150, 1.0, 1.0e10},
             {0.0, 1.0, 1.0}, {-1.0e200, 2.0, 1.0e200}],
    show([{outside(Case), inside(Case)} || Case <- Cases]).

show([]) -> ok;
show([Result | Rest]) ->
    erlang:display(Result),
    show(Rest).

outside({X, Y, Z}) ->
    try chain(X, Y, Z) of
        Value -> {ok, Value}
    catch
        error:Reason:Trace -> {Reason, trace(Trace)}
    end.

inside({X, Y, Z}) when is_float(X), is_float(Y), is_float(Z) ->
    try
        A = X * X,
        B = A / Y,
        C = 1.0 / A,
        D = B - Z * Z,
        {A, B, C, D}
    catch
        error:Reason:Trace -> {Reason, trace(Trace)}
    end.

chain(X, Y, Z) when is_float(X), is_float(Y), is_float(Z) ->
    A = X * X,
    B = A / Y,
    C = 1.0 / A,
    D = B - Z * Z,
    E = D * C,
    {A, B, C, D, E}.

trace([{M, F, Arity, Info} | Rest]) ->
    [{M, F, arity(Arity), proplists_line(Info)} | trace(Rest)];
trace([]) -> [].

arity(A) when is_list(A) -> length(A);
arity(A) -> A.

proplists_line([{line, L} | _]) -> L;
proplists_line([_ | T]) -> proplists_line(T);
proplists_line([]) -> none.
