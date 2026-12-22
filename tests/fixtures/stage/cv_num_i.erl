-module(cv_num_i).
-export([i/2]).
i(X, Y) -> max(X, min(Y, 3)).
