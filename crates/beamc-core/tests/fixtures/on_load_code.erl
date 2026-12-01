-module(on_load_code).
-export([probe/0]).
-on_load(init/0).

probe() -> ready.

init() -> ok.
