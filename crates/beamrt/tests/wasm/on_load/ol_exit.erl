-module(ol_exit).
-on_load(init/0).
init() -> exit(boom).
