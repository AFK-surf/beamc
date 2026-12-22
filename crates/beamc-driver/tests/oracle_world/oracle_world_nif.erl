%% The module whose NIFs `oracle_world` loads (`oracle_world_nif.c`).
-module(oracle_world_nif).
-export([load/3, answer/1, local_answer/1, another/1, zero/1]).
-nifs([answer/1, another/1, zero/1]).

load(s, Path, Info) -> R = erlang:load_nif(Path, Info), oracle_world:id(R);
load(t, Path, Info) -> erlang:load_nif(Path, Info);
load(a, Path, Info) -> R = apply(oracle_world:id(erlang), oracle_world:id(load_nif), [Path, Info]), oracle_world:id(R).

answer(_) -> erlang:nif_error(not_loaded).
another(_) -> erlang:nif_error(not_loaded).
zero(_) -> erlang:nif_error(not_loaded).
local_answer(X) -> R = answer(X), {local, R}.
