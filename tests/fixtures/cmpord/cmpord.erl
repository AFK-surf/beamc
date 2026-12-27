%% `erlc +deterministic cmpord.erl` (OTP 29): `lo/2` orders two terms of unknown type with `<` (`beamrt_bif_cmp`,
%% `exact = 0`).
-module(cmpord).
-export([lo/2]).
lo(A, B) when A < B -> A;
lo(_, B) -> B.
