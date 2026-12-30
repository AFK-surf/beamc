%% Not from Erlang source: a list is read without the test before it (`is_nonempty_list` is outside the strict
%% check), which the loader's checks do not ask for. Assembled by `beam_asm`, as `erlc` would refuse it:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_cons.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_cons.beam", B), halt().'
{module, cv_cons}.
{exports, [{h, 1}, {t, 1}, {th, 1}, {k, 2}]}.
{labels, 9}.
{function, h, 1, 2, [
  {label, 1}, {func_info, {atom, cv_cons}, {atom, h}, 1},
  {label, 2}, {get_hd, {x, 0}, {x, 0}}, return]}.
{function, t, 1, 4, [
  {label, 3}, {func_info, {atom, cv_cons}, {atom, t}, 1},
  {label, 4}, {get_tl, {x, 0}, {x, 0}}, return]}.
{function, th, 1, 6, [
  {label, 5}, {func_info, {atom, cv_cons}, {atom, th}, 1},
  {label, 6}, {get_tl, {x, 0}, {x, 1}}, {get_hd, {x, 1}, {x, 0}}, return]}.
{function, k, 2, 8, [
  {label, 7}, {func_info, {atom, cv_cons}, {atom, k}, 2},
  {label, 8}, {get_list, {x, 1}, {x, 2}, {x, 0}}, return]}.
