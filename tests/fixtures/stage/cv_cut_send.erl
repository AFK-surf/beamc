%% `send` (20) with its answer returned and with it dropped. The certified build admits it on the CUT route only (`data_opcode`).
%% Regenerate: erlc +deterministic cv_cut_send.erl (OTP 29).
-module(cv_cut_send).
-export([one/2, two/3]).

one(P, M) -> P ! M.
two(P, M, N) -> P ! M, [P ! N].
