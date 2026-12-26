%% Not from Erlang source, so that the operands are these: `swap` of two y registers (`yy`) and of an x and a y register (`xy`, `rem2`).
%% `rem2(A, B, M)` is `maps:remove(B, maps:remove(A, M))`, by a `call_ext` and a `call_ext_last`. The certified build admits all three
%% (`data_opcode`). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_swap.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_swap.beam", B), halt().'
{module, cv_swap}.
{exports, [{yy, 2}, {xy, 2}, {rem2, 3}]}.
{labels, 7}.
{function, yy, 2, 2, [
  {label, 1}, {func_info, {atom, cv_swap}, {atom, yy}, 2},
  {label, 2}, {allocate, 2, 2}, {move, {x, 0}, {y, 0}}, {move, {x, 1}, {y, 1}}, {swap, {y, 0}, {y, 1}},
  {move, {y, 0}, {x, 0}}, {deallocate, 2}, return]}.
{function, xy, 2, 4, [
  {label, 3}, {func_info, {atom, cv_swap}, {atom, xy}, 2},
  {label, 4}, {allocate, 1, 2}, {move, {x, 1}, {y, 0}}, {swap, {x, 0}, {y, 0}}, {deallocate, 1}, return]}.
{function, rem2, 3, 6, [
  {label, 5}, {func_info, {atom, cv_swap}, {atom, rem2}, 3},
  {label, 6}, {allocate, 1, 3}, {move, {x, 1}, {y, 0}}, {move, {x, 2}, {x, 1}}, {call_ext, 2, {extfunc, maps, remove, 2}},
  {swap, {x, 0}, {y, 0}}, {move, {y, 0}, {x, 1}}, {call_ext_last, 2, {extfunc, maps, remove, 2}, 1}]}.
