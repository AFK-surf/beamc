%% f(X) -> fun(_) -> X end, without the `test_heap` that `erlc` puts before `make_fun3` and `check_narrow` refuses. As many captures as
%% parameters: the call gets the count as a copy of the arity's register, which the cut check reads (`segprod::count_before`). Every check
%% before it accepts the module; the relocation of the call is refused (`stage-guarded.tsv`). Assembled by `beam_asm` as `cv_tail_apply.S` says.
{module, cv_fun_one}.
{exports, [{f, 1}]}.
{labels, 5}.
{function, f, 1, 2, [
  {label, 1}, {func_info, {atom, cv_fun_one}, {atom, f}, 1},
  {label, 2}, {make_fun3, {f, 4}, 0, 0, {x, 0}, {list, [{x, 0}]}}, return]}.
{function, '-f/1-fun-0-', 2, 4, [
  {label, 3}, {func_info, {atom, cv_fun_one}, {atom, '-f/1-fun-0-'}, 2},
  {label, 4}, {move, {x, 1}, {x, 0}}, return]}.
