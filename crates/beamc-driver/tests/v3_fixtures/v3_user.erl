%% Track 11B: unchanged caller of `v3_mod:val/1` (see `base/` and `ret/`).
-module(v3_user).
-export([caller/1, twice/1]).

caller(N) ->
    case v3_mod:val(N) of
        X when is_integer(X) -> X + 1;
        X -> {other, X}
    end.

twice(N) -> {caller(N), caller(N + 1)}.
