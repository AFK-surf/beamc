%% A test of two constants, which `erlc` never leaves: the cut check on certificates `stage-diff.py` changes (`--certs`,
%% `certcheck_derive::const_cond`). Assembled by `beam_asm` as `cv_tail_apply.S` says.
{module, cv_cut_const}.
{exports, [{c, 1}]}.
{labels, 11}.
{function, c, 1, 6, [
  {label, 5}, {func_info, {atom, cv_cut_const}, {atom, c}, 1},
  {label, 6}, {move, {atom, a}, {x, 1}}, {test, is_eq_exact, {f, 10}, [{x, 1}, {atom, b}]}, return,
  {label, 10}, {move, {atom, no}, {x, 0}}, return]}.
