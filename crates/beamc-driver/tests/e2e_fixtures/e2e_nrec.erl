-module(e2e_nrec).
-export([main/0]).
-record #pt{x = 0, y = 0}.

t(F) -> try F() of V -> V catch error:R -> {error, R} end.
show(V) -> erlang:display(V).

main() ->
    A = e2e_nrec_a,
    Other = records:create(other, pt, [{x, []}, {y, <<1>>}], #{is_exported => true}),
    OtherPriv = records:create(other, pt, [{x, []}, {y, <<1>>}], #{is_exported => false}),
    Own = A:mk_pt(1, 2),
    Pub = A:mk_pub(),
    Mine = #pt{x = 5},
    %% Local field access matches by name only.
    show(t(fun() -> A:local_get_y(Other) end)),
    show(t(fun() -> A:local_get_y(OtherPriv) end)),
    show(t(fun() -> A:local_get_y(Mine) end)),
    show(t(fun() -> A:local_get_y(records:create(m, pt, [{x, 1}], #{is_exported => true})) end)),
    show(t(fun() -> A:local_get_y(Pub) end)),
    %% External field access: module, name and exported.
    show(t(fun() -> A:ext_get_pt_x(Own) end)),
    show(t(fun() -> A:ext_get_pub_a(Pub) end)),
    show(t(fun() -> A:ext_get_pub_a(records:create(e2e_nrec_a, pub, [{a, 7}], #{is_exported => false})) end)),
    show(t(fun() -> A:any_get_x(Other) end)),
    %% External creation needs an exported declaration.
    show(t(fun() -> #e2e_nrec_a:pub{a = 3} end)),
    show(t(fun() -> #e2e_nrec_a:pt{x = 1, y = 2} end)),
    %% Updates, pattern tests.
    show(t(fun() -> A:upd_x(Other) end)),
    show(t(fun() -> A:upd_x(Own) end)),
    show([A:is_local_pt(X) || X <- [Own, Other, Mine, Pub]]),
    show([A:match_any_x(X) || X <- [Own, Other, Mine, Pub]]),
    show([A:match_ext_pub(X) || X <- [Own, Pub]]),
    %% is_exported is part of a record's identity.
    show({Other =:= OtherPriv, Other == OtherPriv, OtherPriv < Other,
          records:is_exported(Other), records:is_exported(OtherPriv)}),
    show({erlang:phash2(Other), erlang:phash2(OtherPriv), erlang:phash2(Own)}),
    show(records:is_exported(Own)),
    Bin = term_to_binary(OtherPriv),
    show({binary_to_term(Bin) =:= OtherPriv, records:is_exported(binary_to_term(Bin))}),
    done.
