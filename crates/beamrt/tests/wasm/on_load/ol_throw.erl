-module(ol_throw).
-on_load(init/0).
init() -> throw(boom).
