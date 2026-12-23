%% Not from Erlang source: a tuple's arity is selected without the `is_tuple` before it, which the certified build does not
%% take, on an x register plain and with a type hint. Assembled by `beam_asm`, as `erlc` would refuse it:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_arity.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_arity.beam", B), halt().'
{module, cv_arity}.
{exports, [{p, 1}, {t, 1}]}.
{labels, 11}.
{function, p, 1, 2, [
  {label, 1}, {func_info, {atom, cv_arity}, {atom, p}, 1},
  {label, 2}, {select_tuple_arity, {x, 0}, {f, 5}, {list, [2, {f, 3}, 3, {f, 4}]}},
  {label, 3}, {move, {atom, two}, {x, 0}}, return,
  {label, 4}, {move, {atom, three}, {x, 0}}, return,
  {label, 5}, {move, {atom, other}, {x, 0}}, return]}.
{function, t, 1, 7, [
  {label, 6}, {func_info, {atom, cv_arity}, {atom, t}, 1},
  {label, 7}, {select_tuple_arity, {tr, {x, 0}, {t_tuple, 1, false, #{}}}, {f, 10}, {list, [1, {f, 8}, 4, {f, 9}]}},
  {label, 8}, {move, {atom, one}, {x, 0}}, return,
  {label, 9}, {move, {atom, four}, {x, 0}}, return,
  {label, 10}, {move, {atom, other}, {x, 0}}, return]}.
