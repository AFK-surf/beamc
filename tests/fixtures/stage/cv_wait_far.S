%% Not from Erlang source: a `receive after T` without clauses whose wait comes back to itself over 20 jumps, more than the 16
%% selection once followed (`recv_wait_ignores_messages`). Assembled by `beam_asm` as `cv_tail_apply.S` says.
{module, cv_wait_far}.
{exports, [{t, 1}]}.
{labels, 24}.
{function, t, 1, 2, [
  {label, 1}, {func_info, {atom, cv_wait_far}, {atom, t}, 1},
  {label, 2}, {allocate, 1, 1}, {move, {x, 0}, {y, 0}},
  {label, 3}, {jump, {f, 4}}, {label, 4}, {jump, {f, 5}}, {label, 5}, {jump, {f, 6}}, {label, 6}, {jump, {f, 7}}, {label, 7}, {jump, {f, 8}}, {label, 8}, {jump, {f, 9}}, {label, 9}, {jump, {f, 10}}, {label, 10}, {jump, {f, 11}}, {label, 11}, {jump, {f, 12}}, {label, 12}, {jump, {f, 13}}, {label, 13}, {jump, {f, 14}}, {label, 14}, {jump, {f, 15}}, {label, 15}, {jump, {f, 16}}, {label, 16}, {jump, {f, 17}}, {label, 17}, {jump, {f, 18}}, {label, 18}, {jump, {f, 19}}, {label, 19}, {jump, {f, 20}}, {label, 20}, {jump, {f, 21}}, {label, 21}, {jump, {f, 22}}, {label, 22}, {jump, {f, 23}},
  {label, 23}, {wait_timeout, {f, 3}, {y, 0}}, timeout, {deallocate, 1}, return]}.
