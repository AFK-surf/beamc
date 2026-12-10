-module(ol_error).
-on_load(init/0).
init() -> error(boom).
