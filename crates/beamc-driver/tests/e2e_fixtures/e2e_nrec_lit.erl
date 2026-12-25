%% A native record literal carries its own is_exported flag. Nothing looks up the declaration: not for
%% a flag that differs from it, nor for a record or a module that does not exist.
%% e2e_nrec_lit_terms.beam holds the literals; e2e_nrec_lit_terms.escript makes it.
-module(e2e_nrec_lit).
-export([main/0]).

main() ->
    T = e2e_nrec_lit_terms,
    A = e2e_nrec_a,
    %% e2e_nrec_a declares pub exported and pt private.
    show(pub_exported, T:pub_exported(), a, fun(R) -> R#e2e_nrec_a:pub.a end),
    show(pub_private, T:pub_private(), a, fun(R) -> R#e2e_nrec_a:pub.a end),
    show(pt_exported, T:pt_exported(), x, fun(R) -> R#e2e_nrec_a:pt.x end),
    show(pt_private, T:pt_private(), x, fun(R) -> R#e2e_nrec_a:pt.x end),
    show(undeclared_exported, T:undeclared_exported(), b, fun(R) -> R#e2e_nrec_a:nope.b end),
    show(undeclared_private, T:undeclared_private(), b, fun(R) -> R#e2e_nrec_a:nope.b end),
    show(no_module_exported, T:no_module_exported(), b, fun(R) -> R#no_such_module:r.b end),
    show(no_module_private, T:no_module_private(), b, fun(R) -> R#no_such_module:r.b end),
    erlang:display({T:pub_exported() =:= A:mk_pub(), T:pub_private() =:= A:mk_pub(),
                    T:pt_exported() =:= A:mk_pt(1, 2), T:pt_private() =:= A:mk_pt(1, 2),
                    T:pub_private() < T:pub_exported()}),
    ok.

%% The flag, the flags byte of the external format, a read by name, a read through the external reference.
show(Name, R, Field, External) ->
    <<131, 67, _:32, Flags, _/binary>> = term_to_binary(R),
    Read = try External(R) catch error:{Reason, _} -> Reason end,
    erlang:display({Name, records:is_exported(R), Flags, records:get(Field, R), Read}).
