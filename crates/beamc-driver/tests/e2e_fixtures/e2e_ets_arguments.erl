%% ETS at the edges of its arguments: the specs `ets:select_replace/2` takes, options, default objects,
%% keys that are not there, the end of a table. The expected output is OTP 29.1.2's.
-module(e2e_ets_arguments).
-export([main/0]).

main() -> replace(), keys(), rest(), failures(), records(), identifiers(), heir().

n(X) when is_reference(X) -> ref; n(X) -> X.
rc(Ty, KP, MS) -> T = ets:new(x, [Ty, {keypos, KP}]), ets:insert(T, [{1, a}, {2, b}, {{t, 1}, c}]), R = try ets:select_replace(T, MS) catch _:E -> E end, L = sort(ets:tab2list(T)), ets:delete(T), {R, L}.

%% No `lists` module here: the test links only this one.
number(L) -> number(1, L).
number(I, [X | L]) -> [{I, X} | number(I + 1, L)];
number(_, []) -> [].

sort([X | L]) -> sort([Y || Y <- L, Y < X]) ++ [X | sort([Y || Y <- L, Y >= X])];
sort([]) -> [].

replace() ->
 H = {'$1', '$2'},
 Ms = [{H, [], ['$_']}, {H, [], [{{'$1', n}}]}, {H, [], [{{'$2', n}}]}, {H, [], [{{{element, 1, '$_'}, n}}]}, {H, [], [{{{element, 2, '$_'}, n}}]}, {H, [], [{{'$1'}}]}, {H, [], ['$1']},
  {H, [], [x, '$_']}, {H, [], ['$_', '$_']}, {H, [], []}, {H, [], [{const, {1, z}}]}, {{1, '$2'}, [], [{{1, n}}]}, {{1, '$2'}, [], [{{{const, 1}, n}}]}, {{1, '$2'}, [], [{{1.0, n}}]}, {{1, '$2'}, [], [{{2, n}}]},
  {{1, '$2'}, [], [{const, {1, n}}]}, {{{t, 1}, '_'}, [], [{{{{t, 1}}, n}}]}, {{{t, 1}, '_'}, [], [{{{const, {t, 1}}, n}}]}, {{{t, '$1'}, '_'}, [], [{{{{t, '$1'}}, n}}]}, {{'_', '_'}, [], [{{'$1', n}}]}, {{'_', '_'}, [], [{{'_', n}}]},
  {'_', [], ['$_']}, {'$1', [], ['$1']}, {'$1', [], ['$_']}, {'_', [], [{{x, n}}]}, {'$1', [], [{{{element, 1, '$1'}, n}}]}, {'$1', [], [{{{element, 1, '$_'}, n}}]}, {{a, '_'}, [], [{{a, n}}]}, {{a, '_'}, [], ['$_']}, {{'$1', '$1'}, [], [{{'$1', '$1'}}]}, {H, [], ['$$']}, {{'$1', '$2', '$3'}, [], [{{'$1', '$2'}}]}, {{'$1'}, [], [{{'$1', x}}]}, {{1, '$1'}, [], [{{'$_', 1}}]}, {H, [], [{'$1', n}]}, {H, [], [{{'$1', {foo}}}]}, {H, [false], [{{'$2', x}}]}, {{"s", '_'}, [], [{{"s", 1}}]}, {{"s", '_'}, [], [{{[$s], 1}}]}, {{[], '_'}, [], [{{[], 1}}]}, {{#{}, '_'}, [], [{{#{}, 1}}]}],
 [erlang:display({replace, Ty, KP, I, rc(Ty, KP, [M])}) || Ty <- [set, ordered_set, bag, duplicate_bag], KP <- [1, 2], {I, M} <- number(Ms)],
 S = fun(MS) -> rc(set, 1, MS) end,
 erlang:display([S(X) || X <- [[], [{H, [], ['$_']}, {H, [], [{{'$2', 1}}]}], [{H, [], ['$_']}|x], x]]),
 New = [[{decentralized_counters, D}, {write_concurrency, W}] || D <- [true, false], W <- [true, false, auto]] ++ [[{write_concurrency, W}] || W <- [true, false, auto]] ++ [[{heir, X}] || X <- [self(), none, x, undefined]] ++ [[{write_concurrency, auto}, {decentralized_counters, false}], [{write_concurrency, auto}, {write_concurrency, false}], [{decentralized_counters, false}, private, {write_concurrency, true}], [private, {write_concurrency, auto}], [private, {write_concurrency, true}, {read_concurrency, true}]],
 [erlang:display({options, Ty, I, try T = ets:new(x, [Ty|O]), [ets:info(T, K) || K <- [write_concurrency, decentralized_counters, read_concurrency]] catch _:E -> E end}) || Ty <- [set, ordered_set, bag, duplicate_bag], {I, O} <- number(New)],
 T0 = ets:new(x, []),
 erlang:display([try ets:setopts(T0, O) catch _:E -> E end || O <- [{heir, self()}, [{heir, none}, {heir, self(), 1}], {heir, none, x}, [{heir, self()}]]]),
 O0 = ets:new(x, [ordered_set]), ets:insert(O0, [{'$end_of_table', 1}, {zz, 2}, {1, 1}]),
 erlang:display([try ets:F(O0, '$end_of_table') catch _:E -> E end || F <- [next, prev, lookup, member, next_lookup, prev_lookup]]),
 erlang:display([try ets:F(O0) catch _:E -> E end || F <- [first, last, tab2list, first_lookup]]),
 H0 = ets:new(x, [set]), ets:insert(H0, [{'$end_of_table', 1}]),
 erlang:display([try ets:F(H0, '$end_of_table') catch _:E -> E end || F <- [next, prev, next_lookup]]),
 erlang:display([try ets:info(X, size) catch _:E -> E end || X <- [1, "a", {}, 1.0, self(), nosuch]]),
 erlang:display([try ets:info(X) catch _:E -> E end || X <- [1, "a", {}, 1.0, self(), nosuch]]).

c(Ty, MS, Rows) -> T = ets:new(x, [Ty]), ets:insert(T, Rows), R = try ets:select_replace(T, MS) catch _:E -> E end, L = sort(ets:tab2list(T)), ets:delete(T), {R, L}.

keys() ->
 B = <<"b">>, G = 1 bsl 70, F = 2.5, M = #{a => 1},
 Ks = [B, G, F, M, #{}, {B, G}, [B|c], fun lists:append/1, {}, {t}, [], '_', '$_', '$$', '$0', '$1', '$x', '$01', "ab", [{t, 1}], <<1:3>>],
 [erlang:display({k, I, c(set, [{{K, '_'}, [], [{{K, n}}]}], [{K, 1}]), c(set, [{{K, '_'}, [], [{{{const, K}, n}}]}], [{K, 1}]), c(set, [{{K, '_'}, [], [{const, {K, n}}]}], [{K, 1}])}) || {I, K} <- number(Ks)],
 T = fun(P, B1) -> c(set, [{{P, '$9'}, [], [B1]}], [{{t, 1}, 1}, {{t, {1, 2}}, 1}, {[a, b], 1}, {[a|c], 1}, {1, 1}]) end,
 Rs = [T({t, '$1'}, {{{{t, '$1'}}, n}}), T({t, '$1'}, {{{const, {t, '$1'}}, n}}), T({t, '_'}, {{{{t, '_'}}, n}}), T({t, {'$1', 2}}, {{{{t, {{'$1', 2}}}}, n}}), T({t, {'$1', 2}}, {{{{t, {const, {'$1', 2}}}}, n}}), T({t, {1, 2}}, {{{{t, {const, {1, 2}}}}, n}}),
  T(['$1', b], {{['$1', b], n}}), T(['$1'|'$2'], {{['$1'|'$2'], n}}), T(['$1'|'$2'], {{['$2'|'$1'], n}}), T([a|'$1'], {{[{const, a}|'$1'], n}}), T([a|c], {{[a|c], n}}), T([a|c], {{{const, [a|c]}, n}}),
  T({t, 1}, {{{{t, {const, 1}}}, n}}), T({t, 1}, {{{element, 1, '$_'}, n}}), T({t, 1}, {{{element, 2, '$_'}, n}}), T('$1', {{'$01', n}}), T('$01', {{'$1', n}}), T('$1', {{'$1', {hd, '$9'}}}), T('$1', {{'$1', {hd, []}, 1}}), T({t, '$1'}, {{{'+', 1, 1}, n}}), T(1, {{{'+', 1, 0}, n}}), T('$1', {{'$1'}}), T('$1', {{}})],
 [erlang:display({t, R}) || R <- Rs],
 [erlang:display({many, c(set, X, [{1, a}, {2, b}])}) || X <- [[{{1, '_'}, [], [{{1, x}}]}, {{2, '_'}, [], [{{2, y}}]}], [{{'$1', a}, [], [{{'$1', x}}]}, {'_', [], ['$_']}], [{{'$1', '$2'}, [{hd, '$2'}], [{{'$1', x}}]}], [{{'$1', '$2'}, [], [{{'$1', {hd, '$2'}}}]}, {'_', [], ['$_']}]]],
 [erlang:display({dbag, c(Ty, [{{'$1', '$2'}, [{'>', '$2', 1}], [{{'$1', x}}]}], [{1, 1}, {1, 2}, {1, 3}, {2, 5}])}) || Ty <- [duplicate_bag, bag]],
 [erlang:display({ord, c(ordered_set, X, [{1.0, a}, {2, b}])}) || X <- [[{{1, '_'}, [], [{{1, x}}]}], [{{1.0, '_'}, [], [{{1.0, x}}]}], [{{1, '_'}, [], [{{1.0, x}}]}], [{{'$1', '_'}, [], [{{'$1', x}}]}]]],
 U = fun(Ty, G1) -> T1 = ets:new(x, [Ty]), ets:insert(T1, [{k, 1, 2, x}]), R = try G1(T1) catch _:E -> E end, L = sort(ets:tab2list(T1)), ets:delete(T1), {R, L} end,
 [erlang:display({u, I, [U(Ty, X) || Ty <- [set, bag]]}) || {I, X} <- number([
   fun(X) -> ets:update_counter(X, zz, []) end, fun(X) -> ets:update_counter(X, zz, x) end, fun(X) -> ets:update_counter(X, zz, [], {d, 0}) end, fun(X) -> ets:update_counter(X, zz, [x], {d, 0}) end, fun(X) -> ets:update_counter(X, k, [], x) end,
   fun(X) -> ets:update_counter(X, k, [{2, 1}|x]) end, fun(X) -> ets:update_counter(X, zz, 1, {d}) end, fun(X) -> ets:update_counter(X, zz, 1, {}) end, fun(X) -> ets:update_counter(X, zz, {3, 1}, {d, 0, 5, y}) end, fun(X) -> ets:update_counter(X, zz, [{2, 1}, {4, 1}], {d, 0, 5, y}) end,
   fun(X) -> ets:update_element(X, zz, [], {d, 0}) end, fun(X) -> ets:update_element(X, zz, x, {d, 0}) end, fun(X) -> ets:update_element(X, zz, {1, 1}, {d, 0}) end, fun(X) -> ets:update_element(X, k, {2, 1}, {}) end, fun(X) -> ets:update_element(X, zz, {2, 1}, {}) end, fun(X) -> ets:update_element(X, zz, {2, 1}, {d}) end,
   fun(X) -> ets:update_element(X, zz, [{2, 1}|x]) end, fun(X) -> ets:update_element(X, zz, []) end, fun(X) -> ets:update_element(X, k, [{2, 1}|x]) end, fun(X) -> ets:update_element(X, zz, {a, b}) end, fun(X) -> ets:update_element(X, k, {a, b}) end, fun(X) -> ets:update_element(X, k, x, {}) end, fun(X) -> ets:update_counter(X, k, {2, 1}, {}) end, fun(X) -> ets:update_counter(X, k, {2, 1}, {a}) end])].

r(F) -> try F() catch _:E -> E end.

new(Ty) -> T = ets:new(x, [Ty]), ets:insert(T, [{k, 10, 20, x}, {1, a}]), T.

rest() ->
 [erlang:display({Ty, [begin T = new(Ty), {r(fun() -> F(T) end), sort(ets:tab2list(T))} end || F <- [
   fun(T) -> ets:update_counter(T, k, []) end, fun(T) -> ets:update_counter(T, k, 1, {}) end,
   fun(T) -> ets:update_counter(T, k, [{2, 1}, {3, 5}], {d, 0, 0}) end, fun(T) -> ets:setopts(T, [{heir, none}, {heir, none}]) end,
   fun(T) -> ets:select_replace(T, [{'$1', [], ['$1']}]) end]]}) || Ty <- [set, ordered_set, bag, duplicate_bag]],
 erlang:display([ets:info(ets:new(x, O), compressed) || O <- [[], [compressed], [ordered_set, compressed]]]),
 erlang:display([r(fun() -> apply(erlang, F, [1, 1, N]) end) || F <- [adler32_combine, crc32_combine], N <- [(1 bsl 32) - 1, 1 bsl 32, -1]]).

%% A call that fails in a body gives 'EXIT' at its place; in a guard it fails the guard.
failures() ->
 T = ets:new(x, []), ets:insert(T, {1, []}), V = '$2', H = {hd, V},
 Bs = [[{{a, H}}], [[a, H]], [H], [{is_atom, H}], [{element, 1, {{H, 2}}}], [#{a => H}], [{{{element, 9, {{a}}}, H}}], [{{{{b, H}}}}], [{size, {{H, 1}}}], [H, x], [{{H}}, x], [{{x, {{y, {tl, V}}}}}],
   [{{{'+', H, 1}, 2}}], [{{{'andalso', H, true}, 1}}], [{{{'andalso', true, H}, 1}}], [{{{'andalso', false, H}, 1}}], [{{{'orelse', H, true}, 1}}], [{{{'orelse', false, H}, 1}}], [{{{'orelse', true, H}, 1}}], [{{{'andalso', x, true}, 1}}], [{{{'andalso', true, x}, 1}}], [{{{'orelse', false, x}, 1}}],
   [{{{'and', true, x}, 1}}], [{{{'not', x}, 1}}], [{{{'=:=', H, {const, 'EXIT'}}, 1}}], [#{H => 1}], [[H|H]], [{{{'andalso', H}, 1}}], [{{{map_get, a, #{}}, 1}}], [{{{is_record, V, a, x}, 1}}], [{{{'==', H, 'EXIT'}, 1}}]],
 [erlang:display({b, I, try ets:select(T, [{{'$1', V}, [], B}]) catch _:E -> E end, try element(2, erlang:match_spec_test({1, []}, [{{'$1', V}, [], B}], table)) catch _:E -> E end}) || {I, B} <- number(Bs)],
 Gs = [[{is_atom, H}], [{'orelse', true, H}], [{'orelse', H, true}], [{is_tuple, {{H}}}], [{'==', 'EXIT', H}], [{'not', {is_atom, H}}], [{'or', true, {is_atom, H}}], [{'andalso', false, H}], [{'not', {'andalso', false, H}}], [H], [x], ['EXIT'], [{is_list, [H]}], [{is_map, #{a => H}}]],
 [erlang:display({g, I, try ets:select(T, [{{'$1', V}, G, [ok]}]) catch _:E -> E end}) || {I, G} <- number(Gs)],
 [erlang:display({tr, I, try erlang:match_spec_test([1, []], [{['$1', V], [], B}], trace) catch _:E -> E end}) || {I, B} <- number([[H], [{message, H}], [{message, {{H, 1}}}], [{message, x}, H], [H, {message, x}], [{return_trace}, {message, {hd, {hd, V}}}], [{message, false}, H]])].

records() -> T = ets:new(x, []), ets:insert(T, {1, {a, 2}}), V = '$2',
 [erlang:display({P, N, A, try ets:select(T, [{{'$1', V}, [], [{is_record, A, P, N}]}]) catch _:E -> E end}) || A <- [V, '$1'], P <- [a, 1], N <- [2, 3, 0, -1, x, 1 bsl 70, 2.0, []]],
 [erlang:display({P, try ets:select(T, [{{'$1', V}, [], [{is_record, V, P}]}]) catch _:E -> E end}) || P <- [a, b, 1]].

%% An unnamed table is identified by a reference, wherever it comes from; a named one by its name.
identifiers() ->
 S = self(), T = ets:new(plain, [public]), N = ets:new(ids_named, [named_table, public]), W = ets:whereis(ids_named),
 erlang:display([is_reference(T), is_integer(T), N, is_reference(W), W =:= T, ets:info(T, id) =:= T, ets:info(N, id) =:= W, ets:info(W, id) =:= W, ets:rename(T, other) =:= T, ets:rename(W, renamed), ets:info(W, name)]),
 erlang:display([lists:member(T, ets:all()), lists:member(renamed, ets:all()), lists:member(W, ets:all())]),
 ets:insert(T, {a, 1}), ets:insert(W, {b, 2}),
 erlang:display([ets:lookup(binary_to_term(term_to_binary(T)), a), ets:lookup(renamed, b), ets:lookup(W, b)]),
 P = spawn(fun() -> receive {go, X} -> S ! {got, ets:lookup(X, a), X} end end), P ! {go, T},
 receive {got, L, T} -> erlang:display(L) end,
 {G, M} = spawn_monitor(fun() -> receive {'ETS-TRANSFER', X, S, d} -> S ! {given, X =:= T, ets:info(X, owner) =:= self()} end end),
 ets:give_away(T, G, d), receive {given, A, B} -> erlang:display([A, B]) end, receive {'DOWN', M, _, _, _} -> ok end,
 erlang:display([r(fun() -> ets:info(T) end), r(fun() -> ets:lookup(T, a) end), r(fun() -> ets:lookup(1, a) end), r(fun() -> ets:lookup(make_ref(), a) end), r(fun() -> ets:insert(1, {a}) end)]).

%% `{heir, Pid}` hands the table over without a message, `{heir, Pid, Data}` with one.
heir() ->
 S = self(),
 Give = fun(Opt) ->
   {P, M} = spawn_monitor(fun() -> ets:new(given, [named_table, Opt]) end),
   receive {'DOWN', M, process, P, _} -> ok end,
   receive {'ETS-TRANSFER', given, P, D} -> D after 0 -> none end
 end,
 {Dead, DM} = spawn_monitor(fun() -> ok end), receive {'DOWN', DM, _, _, _} -> ok end,
 [begin T = ets:new(x, [{heir, Dead, d}]), B = ets:info(T, heir), ets:setopts(T, {heir, S}), erlang:display([B, ets:info(T, heir) =:= S]) end || _ <- [1]],
 [begin D = Give(Opt), erlang:display({D, ets:info(given, owner) =:= S}), ets:delete(given) end || Opt <- [{heir, S}, {heir, S, data}]],
 ok.
