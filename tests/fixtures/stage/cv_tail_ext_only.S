%% Not from Erlang source, as OTP's validator refuses it: a `call_ext_only` while the `try` of the same frame is open. The lifter
%% refuses it (`lift.rs`, "tail call inside an exception handler region"). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_tail_ext_only.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_tail_ext_only.changed", B), halt().'
{module, cv_tail_ext_only}.
{exports, [{t, 1}]}.
{labels, 4}.
{function, t, 1, 2, [
  {label, 1}, {func_info, {atom, cv_tail_ext_only}, {atom, t}, 1},
  {label, 2}, {allocate, 1, 1}, {'try', {y, 0}, {f, 3}}, {call_ext_only, 1, {extfunc, lists, reverse, 1}},
  {label, 3}, {try_case, {y, 0}}, {deallocate, 1}, return]}.
