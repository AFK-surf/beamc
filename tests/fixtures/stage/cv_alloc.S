%% A heap need written as an alloc list, `{alloc, [{words, _}, {floats, _}, {funs, _}]}`, in `test_heap` and in `allocate_heap`: `erlc` writes one
%% before a float or a fun is built. No heap word is used, so nothing after `check_narrow` refuses the module. Assembled by `beam_asm` as
%% `cv_tail_apply.S` says.
{module, cv_alloc}.
{exports, [{t, 1}, {a, 1}]}.
{labels, 5}.
{function, t, 1, 2, [
  {label, 1}, {func_info, {atom, cv_alloc}, {atom, t}, 1},
  {label, 2}, {test_heap, {alloc, [{words, 2}, {floats, 1}, {funs, 1}]}, 1}, return]}.
{function, a, 1, 4, [
  {label, 3}, {func_info, {atom, cv_alloc}, {atom, a}, 1},
  {label, 4}, {allocate_heap, 1, {alloc, [{words, 3}, {floats, 0}, {funs, 1}]}, 1}, {move, {x, 0}, {y, 0}}, {call, 1, {f, 2}},
  {move, {y, 0}, {x, 0}}, {deallocate, 1}, return]}.
