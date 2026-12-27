%% cutrt.sh's program for an order's slow path, under --cut-switch: `<` (is_lt) and `>=` (is_ge) on two terms of unknown type
%% that are not small integers (BifCmp). Each is asked of two terms with one value, of a smaller and a greater one, and of
%% these the other way round. The first two are lists that a builtin makes anew at each call, as in cutcmp; the others are
%% {List, 1} and {List, 2} on them, so the answer comes after the whole lists. Two atoms do not decide it: `vsn` and `shape`
%% are in no code here, so the image's atom table does not name them, and C29 leaves their order undecided. A wrong answer
%% ends in a clause that does not match: Raise.
-module(cutord).
-export([main/0]).
-compile(no_type_opt).
-shape({a, [x, 2.5 | y], <<"bytes">>, 1267650600228229401496703205376}).
main() -> equal(attributes()).
attributes() -> erlang:get_module_info(cutord, attributes).
pair(A, N) -> {A, N}.
%% two lists with one value
equal(A) -> B = attributes(), equal(A, B).
equal(A, B) -> is_no(lt(A, B)), equal_ge(A, B).
equal_ge(A, B) -> is_yes(ge(A, B)), other(pair(A, 1), B).
%% a smaller and a greater tuple
other(X, B) -> Y = pair(B, 2), less(X, Y).
less(X, Y) -> is_yes(lt(X, Y)), less_ge(X, Y).
less_ge(X, Y) -> is_no(ge(X, Y)), greater(Y, X).
%% a greater and a smaller one
greater(X, Y) -> is_no(lt(X, Y)), greater_ge(X, Y).
greater_ge(X, Y) -> is_yes(ge(X, Y)), stop().
lt(X, Y) when X < Y -> yes;
lt(_, _) -> no.
ge(X, Y) when X >= Y -> yes;
ge(_, _) -> no.
is_yes(yes) -> ok.
is_no(no) -> ok.
stop() -> erlang:halt(0, []).
