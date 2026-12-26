%% Not from Erlang source, so that the operands are these: a `make_fun3` that captures a y register and writes one (`mk`), a `select_val`
%% and a `select_tuple_arity` on a y register (`sel`, `tup`), a literal moved into a y register (`lit`), and `is_map` of a y register
%% (`map`). The certified build admits all of them (`data_opcode`). Assembled by `beam_asm`:
%% erl -noshell -eval '{ok, [M, E, A | T]} = file:consult("cv_yreg.S"), {module, N} = M, {exports, X} = E, {labels, L} = A, Fs = [{function, F, Y, Z, C} || {function, F, Y, Z, C} <- T], {ok, B} = beam_asm:module({N, X, [], #{}, Fs, L}, [], [], []), ok = file:write_file("cv_yreg.beam", B), halt().'
{module, cv_yreg}.
{exports, [{mk, 2}, {sel, 2}, {tup, 2}, {lit, 1}, {map, 2}]}.
{labels, 25}.
{function, id, 1, 2, [
  {label, 1}, {func_info, {atom, cv_yreg}, {atom, id}, 1},
  {label, 2}, return]}.
{function, mk, 2, 4, [
  {label, 3}, {func_info, {atom, cv_yreg}, {atom, mk}, 2},
  {label, 4}, {allocate, 2, 2}, {move, {x, 1}, {y, 0}}, {move, {x, 0}, {y, 1}}, {call, 1, {f, 2}},
  {test_heap, {alloc, [{words, 0}, {floats, 0}, {funs, 1}]}, 1}, {make_fun3, {f, 24}, 0, 0, {y, 1}, {list, [{x, 0}, {y, 0}]}},
  {move, {y, 1}, {x, 0}}, {deallocate, 2}, return]}.
{function, sel, 2, 6, [
  {label, 5}, {func_info, {atom, cv_yreg}, {atom, sel}, 2},
  {label, 6}, {allocate, 1, 2}, {move, {x, 1}, {y, 0}}, {call, 1, {f, 2}},
  {select_val, {y, 0}, {f, 9}, {list, [{atom, a}, {f, 7}, {atom, b}, {f, 8}]}},
  {label, 7}, {move, {atom, one}, {x, 0}}, {deallocate, 1}, return,
  {label, 8}, {deallocate, 1}, return,
  {label, 9}, {move, {y, 0}, {x, 0}}, {deallocate, 1}, return]}.
{function, tup, 2, 11, [
  {label, 10}, {func_info, {atom, cv_yreg}, {atom, tup}, 2},
  {label, 11}, {allocate, 1, 2}, {move, {x, 1}, {y, 0}}, {call, 1, {f, 2}}, {test, is_tuple, {f, 14}, [{y, 0}]},
  {select_tuple_arity, {y, 0}, {f, 14}, {list, [1, {f, 12}, 2, {f, 13}]}},
  {label, 12}, {get_tuple_element, {y, 0}, 0, {x, 0}}, {deallocate, 1}, return,
  {label, 13}, {get_tuple_element, {y, 0}, 1, {x, 0}}, {deallocate, 1}, return,
  {label, 14}, {deallocate, 1}, return]}.
{function, lit, 1, 16, [
  {label, 15}, {func_info, {atom, cv_yreg}, {atom, lit}, 1},
  {label, 16}, {allocate, 1, 1}, {move, {literal, {k, [1, 2]}}, {y, 0}}, {call, 1, {f, 2}},
  {test_heap, 3, 1}, {put_tuple2, {x, 0}, {list, [{x, 0}, {y, 0}]}}, {deallocate, 1}, return]}.
{function, map, 2, 18, [
  {label, 17}, {func_info, {atom, cv_yreg}, {atom, map}, 2},
  {label, 18}, {allocate, 1, 2}, {move, {x, 1}, {y, 0}}, {call, 1, {f, 2}}, {test, is_map, {f, 19}, [{y, 0}]},
  {move, {atom, yes}, {x, 0}}, {deallocate, 1}, return,
  {label, 19}, {deallocate, 1}, return]}.
{function, '-mk/2-fun-0-', 3, 24, [
  {label, 23}, {func_info, {atom, cv_yreg}, {atom, '-mk/2-fun-0-'}, 3},
  {label, 24}, {test_heap, 4, 3}, {put_tuple2, {x, 0}, {list, [{x, 0}, {x, 1}, {x, 2}]}}, return]}.
