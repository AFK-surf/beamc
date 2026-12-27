%% cutrt.sh's program for term `+` and `-` under --cut-switch (BifAdd, BifSub).
%% The build takes the address of no literal, so heap bignums are built at runtime with erlang:bsl/2.
%% A wrong answer ends in a clause that does not match: Raise.
-module(cutarith).
-export([main/0]).
-compile(no_type_opt).
main() ->
    A = big(1, 64),
    B = big(1, 63),
    check_add(A, B),
    check_sub(A, B),
    check_add(A, 5),
    check_sub(5, A),
    stop().
big(X, N) -> X bsl N.
add_val(A, B) -> A + B.
sub_val(A, B) -> A - B.
check_add(A, B) ->
    C = add_val(A, B),
    check_eq(C, add_val(B, A)).
check_sub(A, B) ->
    C = sub_val(A, B),
    check_eq(C, -sub_val(B, A)).
check_eq(X, X) -> ok.
stop() -> erlang:halt(0, []).
