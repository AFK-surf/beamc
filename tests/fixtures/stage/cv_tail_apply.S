%% Not from Erlang source, as OTP's validator refuses it: an `apply_last` while the `try` of the same frame is open. The lifter
%% refuses it (`lift.rs`, "tail call inside an exception handler region"). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_tail_apply.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_tail_apply.changed", B), halt().'
{module, cv_tail_apply}.
{exports, [{t, 2}]}.
{labels, 4}.
{function, t, 2, 2, [
  {label, 1}, {func_info, {atom, cv_tail_apply}, {atom, t}, 2},
  {label, 2}, {allocate, 1, 2}, {'try', {y, 0}, {f, 3}}, {apply_last, 0, 1},
  {label, 3}, {try_case, {y, 0}}, {deallocate, 1}, return]}.
