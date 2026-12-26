%% A `call_ext` of `m:g/1`, which no module of the program defines and which is no BIF: its lift is a fallback `apply`, and the certified
%% build refuses it after lifting (`refused_instr`).
%% Regenerate: erlc +deterministic cv_remote.erl (OTP 29).
-module(cv_remote).
-export([call/1]).

call(X) -> [m:g(X)].
