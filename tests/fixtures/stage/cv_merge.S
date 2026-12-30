%% Not from Erlang source, as `erlc` would merge blocks 3 and 4: a `select_val` with two arms of the same code, one of them
%% entered twice. The selected code has that code once, at a label of its own, and the strict linear check refuses it
%% (`matcher.rs` `join`: the block does not start with the state it has on the edge). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_merge.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_merge.beam", B), halt().'
{module, cv_merge}.
{exports, [{m, 3}]}.
{labels, 6}.
{function, m, 3, 2, [
  {label, 1}, {func_info, {atom, cv_merge}, {atom, m}, 3},
  {label, 2}, {select_val, {x, 0}, {f, 5}, {list, [{atom, six}, {f, 3}, {atom, seven}, {f, 4}, {atom, five}, {f, 3}]}},
  {label, 3}, {move, {x, 1}, {x, 0}}, return,
  {label, 4}, {move, {x, 1}, {x, 0}}, return,
  {label, 5}, {move, {x, 2}, {x, 0}}, return]}.
