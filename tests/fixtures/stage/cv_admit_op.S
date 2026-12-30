%% Tail calls of the builtins #2417 and #2425 let certified code call. `erlc` writes most of them as `bif`, `gc_bif` or a test, which
%% `check_narrow` refuses, so each is a `call_ext_only` here. Assembled by `beam_asm` as `cv_tail_apply.S` says.
{module, cv_admit_op}.
{exports, [{f1, 1}, {f2, 1}, {f3, 0}, {f4, 0}, {f5, 1}, {f6, 2}, {f7, 2}, {f8, 2}, {f9, 1}, {f10, 2}, {f11, 3}, {f12, 1}, {f13, 1}, {f14, 2}, {f15, 2}]}.
{labels, 31}.
{function, f1, 1, 2, [{label, 1}, {func_info, {atom, cv_admit_op}, {atom, f1}, 1},
  {label, 2}, {call_ext_only, 1, {extfunc, erlang, whereis, 1}}]}.
{function, f2, 1, 4, [{label, 3}, {func_info, {atom, cv_admit_op}, {atom, f2}, 1},
  {label, 4}, {call_ext_only, 1, {extfunc, erlang, get, 1}}]}.
{function, f3, 0, 6, [{label, 5}, {func_info, {atom, cv_admit_op}, {atom, f3}, 0},
  {label, 6}, {call_ext_only, 0, {extfunc, erlang, node, 0}}]}.
{function, f4, 0, 8, [{label, 7}, {func_info, {atom, cv_admit_op}, {atom, f4}, 0},
  {label, 8}, {call_ext_only, 0, {extfunc, erlang, nodes, 0}}]}.
{function, f5, 1, 10, [{label, 9}, {func_info, {atom, cv_admit_op}, {atom, f5}, 1},
  {label, 10}, {call_ext_only, 1, {extfunc, erlang, node, 1}}]}.
{function, f6, 2, 12, [{label, 11}, {func_info, {atom, cv_admit_op}, {atom, f6}, 2},
  {label, 12}, {call_ext_only, 2, {extfunc, erlang, 'band', 2}}]}.
{function, f7, 2, 14, [{label, 13}, {func_info, {atom, cv_admit_op}, {atom, f7}, 2},
  {label, 14}, {call_ext_only, 2, {extfunc, erlang, 'bor', 2}}]}.
{function, f8, 2, 16, [{label, 15}, {func_info, {atom, cv_admit_op}, {atom, f8}, 2},
  {label, 16}, {call_ext_only, 2, {extfunc, erlang, 'bxor', 2}}]}.
{function, f9, 1, 18, [{label, 17}, {func_info, {atom, cv_admit_op}, {atom, f9}, 1},
  {label, 18}, {call_ext_only, 1, {extfunc, erlang, error, 1}}]}.
{function, f10, 2, 20, [{label, 19}, {func_info, {atom, cv_admit_op}, {atom, f10}, 2},
  {label, 20}, {call_ext_only, 2, {extfunc, erlang, error, 2}}]}.
{function, f11, 3, 22, [{label, 21}, {func_info, {atom, cv_admit_op}, {atom, f11}, 3},
  {label, 22}, {call_ext_only, 3, {extfunc, erlang, error, 3}}]}.
{function, f12, 1, 24, [{label, 23}, {func_info, {atom, cv_admit_op}, {atom, f12}, 1},
  {label, 24}, {call_ext_only, 1, {extfunc, erlang, throw, 1}}]}.
{function, f13, 1, 26, [{label, 25}, {func_info, {atom, cv_admit_op}, {atom, f13}, 1},
  {label, 26}, {call_ext_only, 1, {extfunc, erlang, atom_to_list, 1}}]}.
{function, f14, 2, 28, [{label, 27}, {func_info, {atom, cv_admit_op}, {atom, f14}, 2},
  {label, 28}, {call_ext_only, 2, {extfunc, erlang, '=:=', 2}}]}.
{function, f15, 2, 30, [{label, 29}, {func_info, {atom, cv_admit_op}, {atom, f15}, 2},
  {label, 30}, {call_ext_only, 2, {extfunc, erlang, '=/=', 2}}]}.
