%% cutrt.sh's program for a comparison's slow path, under --cut-switch: `=:=` on two terms of unknown type that are not one
%% word (BifCmp). The build takes the address of no literal, so no term with a float, a binary or a bignum in it is written in
%% the code: the operands come from a builtin that makes a new term at each call. None is a map: the build refuses one in an
%% attribute too (ATTR-MAP). A wrong answer ends in a clause that does not match: Raise. No function has two calls before its
%% last one, as in cutheap.
-module(cutcmp).
-export([main/0]).
-compile(no_type_opt).
-shape({a, [x, 2.5 | y], <<"bytes">>, 1267650600228229401496703205376}).
main() -> lists(attributes()).
attributes() -> erlang:get_module_info(cutcmp, attributes).
exports() -> erlang:get_module_info(cutcmp, exports).
md5() -> erlang:get_module_info(cutcmp, md5).
%% two lists with one value, then two that are not: both are lists of pairs, the first pairs differ
lists(A) -> B = attributes(), lists(A, B).
lists(A, B) -> is_same(same(A, B)), pairs(A).
pairs(A) -> B = exports(), pairs(A, B).
pairs(A, B) -> is_other(same(A, B)), binary(md5()).
%% two binaries with one value
binary(A) -> B = md5(), binary(A, B).
binary(A, B) -> is_same(same(A, B)), stop().
same(A, B) when A =:= B -> same;
same(_, _) -> other.
is_same(same) -> ok.
is_other(other) -> ok.
stop() -> erlang:halt(0, []).
