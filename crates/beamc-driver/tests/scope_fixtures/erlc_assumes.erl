-module(erlc_assumes).
%% A function for everything erlc assumes of functions of OTP
%% (`erlc_assumes.txt`): each takes an answer apart, and erlc leaves out the tests that it is what
%% it is.
-compile([export_all, nowarn_export_all, nowarn_unused_vars]).

append(X, Y) -> [{A, _} | _] = lists:append(case Y of [] -> [{X, 1}]; _ -> [{X, 1}, {Y, 2}] end, [{Y, 3}]), A.
append_end(X, L) -> [{A, _} | _] = lists:append(L, [{X, 1}]), A.
subtract(X, Y) -> case lists:subtract([{X, 1}, {Y, 2}], [Y]) of [{A, _} | _] -> A; [] -> no end.
foldl(X, L) -> {A, _} = lists:foldl(fun(E, _) -> {E, 1} end, {X, 0}, L), A.
foldr(X, L) -> {A, _} = lists:foldr(fun(E, _) -> {E, 1} end, {X, 0}, L), A.
droplast(X, Y) -> case lists:droplast([{X, 1}, {Y, 2}]) of [{A, _} | _] -> A; [] -> no end.
dropwhile(F, X, Y) -> case lists:dropwhile(F, [{X, 1}, {Y, 2}]) of [{A, _} | _] -> A; [] -> no end.
duplicate(N, X) -> case lists:duplicate(N, {X, 1}) of [{A, _} | _] -> A; [] -> no end.
filter(F, X, Y) -> case lists:filter(F, [{X, 1}, {Y, 2}]) of [{A, _} | _] -> A; [] -> no end.
map(X, L) -> case lists:map(fun(E) -> {E, X} end, L) of [{A, _} | _] -> A; [] -> no end.
reverse(X, Y) -> [{A, _} | _] = lists:reverse([{X, 1}, {Y, 2}]), A.
sort(X, Y) -> [{A, _} | _] = lists:sort([{X, 1}, {Y, 2}]), A.
takewhile(F, X, Y) -> case lists:takewhile(F, [{X, 1}, {Y, 2}]) of [{A, _} | _] -> A; [] -> no end.
usort(X, Y) -> [{A, _} | _] = lists:usort([{X, 1}, {Y, 2}]), A.
zip(X, L) -> case lists:zip(L, X) of [{A, _} | _] -> A; [] -> no end.
zipwith(X, L) -> case lists:zipwith(fun(A, B) -> {B, A} end, L, X) of [{A, _} | _] -> A; [] -> no end.
mapfoldl(X, L) -> {_, {A, _}} = lists:mapfoldl(fun(E, _) -> {{E, 1}, {E, 2}} end, {X, 0}, L), A.
mapfoldr(X, L) -> {_, {A, _}} = lists:mapfoldr(fun(E, _) -> {{E, 1}, {E, 2}} end, {X, 0}, L), A.
partition(F, X, Y) ->
    case lists:partition(F, [{X, 1}, {Y, 2}]) of {[{A, _} | _], _} -> A; {[], [{B, _} | _]} -> B; _ -> no end.
search(F, L) -> case lists:search(F, L) of {value, V} -> V; false -> no end.
splitwith(F, X, Y) ->
    case lists:splitwith(F, [{X, 1}, {Y, 2}]) of {[{A, _} | _], _} -> A; {[], [{B, _} | _]} -> B; _ -> no end.
unzip(X, Y) -> {[{A, _} | _], [{B, _} | _]} = lists:unzip([{{X, 1}, {Y, 2}}]), [A | B].
keyfind(K, L) -> case lists:keyfind(K, 1, L) of false -> no; T -> element(1, T) end.

m_filter(F, X, Y) -> case maps:filter(F, #{X => {Y, 1}}) of #{X := {A, _}} -> A; _ -> no end.
m_find(X, Y) -> case maps:find(X, #{X => {Y, 1}}) of {ok, {A, _}} -> A; error -> no end.
m_fold(X, M) -> {A, _} = maps:fold(fun(K, _, _) -> {K, 1} end, {X, 0}, M), A.
m_from_keys(X, L) -> case maps:from_keys(L, {X, 1}) of #{X := {A, _}} -> A; _ -> no end.
m_from_list(X, Y) -> case maps:from_list([{X, {Y, 1}}]) of #{X := {A, _}} -> A; _ -> no end.
m_get2(X, Y) -> {A, _} = maps:get(X, #{X => {Y, 1}}), A.
m_keys(X, Y) -> [{A, _} | _] = maps:keys(#{{X, 1} => Y}), A.
m_map(X, Y) -> case maps:map(fun(K, {V, _}) -> {K, V} end, #{X => {Y, 1}}) of #{X := {A, _}} -> A; _ -> no end.
m_merge(X, Y) -> case maps:merge(#{X => {Y, 1}}, #{Y => {X, 2}}) of #{X := {A, _}} -> A; _ -> no end.
m_put(X, Y) -> case maps:put(X, {Y, 2}, #{Y => {X, 1}}) of #{X := {A, _}} -> A; _ -> no end.
m_remove(X, Y) -> case maps:remove(X, #{X => {Y, 1}, Y => {X, 1}}) of #{Y := {A, _}} -> A; _ -> no end.
m_take(X, Y) -> case maps:take(X, #{X => {Y, 1}}) of {{A, _}, _} -> A; error -> no end.
m_to_list(X, Y) -> [{{A, _}, {B, _}} | _] = maps:to_list(#{{X, 1} => {Y, 2}}), [A | B].
m_update_with(X, Y) -> case maps:update_with(X, fun({V, _}) -> {V, 2} end, #{X => {Y, 1}}) of #{X := {A, _}} -> A; _ -> no end.
m_values(X, Y) -> [{A, _} | _] = maps:values(#{X => {Y, 1}}), A.
m_with(L, X, Y) -> case maps:with(L, #{X => {Y, 1}}) of #{X := {A, _}} -> A; _ -> no end.
m_without(L, X, Y) -> case maps:without(L, #{X => {Y, 1}}) of #{X := {A, _}} -> A; _ -> no end.

%% The same of lists that are not empty.
map_some(X, Y) -> [{A, _} | _] = lists:map(fun(E) -> {E, X} end, [X, Y]), A.
foldl_some(X, Y) -> {A, _} = lists:foldl(fun(E, _) -> {E, 1} end, X, [X, Y]), A.
foldr_some(X, Y) -> {A, _} = lists:foldr(fun(E, _) -> {E, 1} end, X, [X, Y]), A.
zip_some(X, L) -> [{A, _} | _] = lists:zip([X], L), A.
zip_some_right(X, L) -> [{_, A} | _] = lists:zip(L, [X]), A.
zipwith_some(X, L) -> [{A, _} | _] = lists:zipwith(fun(A, B) -> {A, B} end, [X], L), A.
zipwith_some_right(X, L) -> [{A, _} | _] = lists:zipwith(fun(A, B) -> {A, B} end, L, [X]), A.
mapfoldl_some(X, Y) -> {[{A, _} | _], {B, _}} = lists:mapfoldl(fun(E, _) -> {{E, 1}, {E, 2}} end, X, [X, Y]), [A | B].
mapfoldr_some(X, Y) -> {[{A, _} | _], {B, _}} = lists:mapfoldr(fun(E, _) -> {{E, 1}, {E, 2}} end, X, [X, Y]), [A | B].
%% Of an iterator erlc knows nothing, and tests what it gets.
m_iterator(M) -> [{K, V} || K := {V, _} <- maps:map(fun(_, V) -> {V, 1} end, maps:iterator(M))].

%% Of these erlc knows that they return a boolean or a list, and of `append/1` nothing.
all(F, L) -> case lists:all(F, L) of true -> yes; false -> no end.
any(F, L) -> case lists:any(F, L) of true -> yes; false -> no end.
append1(L) -> case lists:append(L) of [] -> no; [A | _] -> A end.
flatten(L) -> case lists:flatten(L) of [] -> no; [A | _] -> A end.
prefix(A, B) -> case lists:prefix(A, B) of true -> yes; false -> no end.
suffix(A, B) -> case lists:suffix(A, B) of true -> yes; false -> no end.

%% In place of these erlc puts code of its own. When it no longer does, they are calls of functions of
%% which it assumes something, and the test says so.
m_get3(X, Y) -> {A, _} = maps:get(X, #{Y => {Y, 1}}, {X, 2}), A.
m_new(X, Y) -> #{X := A} = maps:put(X, Y, maps:new()), A.
pi(X) -> math:pi() * X.

%% The same of functions of `erlang` that are written in Erlang.
e_alias() -> case erlang:alias() of R when is_reference(R) -> R end.
e_atom_to_binary(X) -> <<A, _/binary>> = erlang:atom_to_binary(X), A.
e_binary_to_integer(X) -> <<0:(erlang:binary_to_integer(X))>>.
e_convert_time_unit(N, A, B) -> erlang:convert_time_unit(N, A, B) band 1.
e_list_to_integer(X) -> <<0:(erlang:list_to_integer(X))>>.
e_list_to_integer(X, B) -> <<0:(erlang:list_to_integer(X, B))>>.
e_spawn(F) -> case erlang:spawn(F) of P when is_pid(P) -> P end.
e_spawn(N, F) -> case erlang:spawn(N, F) of P when is_pid(P) -> P end.
e_spawn_link(F) -> case erlang:spawn_link(F) of P when is_pid(P) -> P end.
e_spawn_link(N, F) -> case erlang:spawn_link(N, F) of P when is_pid(P) -> P end.
e_spawn_monitor(F) -> {_, R} = erlang:spawn_monitor(F), R.
e_spawn_monitor(N, F) -> {_, R} = erlang:spawn_monitor(N, F), R.
e_spawn_monitor(M, F, A) -> {_, R} = erlang:spawn_monitor(M, F, A), R.
e_spawn_request(A) -> case erlang:spawn_request(A) of R when is_reference(R) -> R end.
e_spawn_request(A, B) -> case erlang:spawn_request(A, B) of R when is_reference(R) -> R end.
e_spawn_request(A, B, C) -> case erlang:spawn_request(A, B, C) of R when is_reference(R) -> R end.
e_spawn_request(A, B, C, D) -> case erlang:spawn_request(A, B, C, D) of R when is_reference(R) -> R end.
e_spawn_request(A, B, C, D, E) -> case erlang:spawn_request(A, B, C, D, E) of R when is_reference(R) -> R end.
