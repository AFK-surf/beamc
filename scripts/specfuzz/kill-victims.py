"""Kill scenarios, victim side (`proofs/SpecFuzz/README.md`, "Processes killed by a signal"): the bodies of the processes
`proofs/SpecFuzz/kill/sfk.erl` kills, as module-level programs 105000-105005 (`run(Sink, X)`;
the sends to Sink are the observable events), written as `diff_beam.py`'s decoded stream for
the Lean runner. The spec has no outcome for a process killed by a signal, so the runner gives
what the victim does when nobody kills it; OTP's and beamc's results with the kill are
`sfk.erl`'s.

usage: kill-victims.py --count 0 --v1-count 1 --otp-bin <OTP bin> --beamc-bin /x --beamrt-lib /x \
           --dump-decoded decoded-k.txt
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools", "diff-fuzz"))
import diff_beam as d
VICTIMS = [
    # name, body
    ("recv", "Sink ! ready, receive go -> Sink ! {got, go} end"),
    ("recv_after", "Sink ! ready, receive go -> Sink ! {got, go} after 5000 -> Sink ! timeout end"),
    ("trap", "process_flag(trap_exit, true), Sink ! ready, receive M -> Sink ! {fwd, M} end"),
    ("busy", "Sink ! a, R = walk(lists:seq(1, X)), Sink ! b, R"),
    ("self_normal", "Sink ! before, exit(self(), normal), Sink ! after_exit"),
    ("self_kill", "Sink ! before, exit(self(), kill), Sink ! after_exit"),
]
d.V1_SHAPE_PROGRAMS = [(n, b, [4500]) for n, b in VICTIMS]
_orig = d.gen_v1_shape_cases
def gen():
    out = []
    for idx, mod, cat, src, h, a in _orig():
        src = src.replace("-module(df_t_", "-module(df_k_")
        src = src.replace("extra(Y) -> Y.", "extra(Y) -> Y.\nwalk([_ | T]) -> walk(T);\nwalk([]) -> done.")
        src = src.replace("-export([run/2,", "-export([run/2, walk/1,")
        out.append((idx + 2000, mod.replace("df_t_", "df_k_"), cat.replace("v1_shape_", "v1_kill_"), src, h, a))
    return out
d.gen_v1_shape_cases = gen
d.gen_v1_record_cases = lambda: []
d.gen_v1_receive_cases = lambda: []
d.gen_v1_asm_cases = lambda: []
d.gen_v1_late_cases = lambda: []
# Only the decoded stream is wanted: the victims block on OTP when nobody kills them (sfk.erl
# gives OTP's and beamc's behaviour with the kill), so the dispatcher run is skipped.
import subprocess
_co = subprocess.check_output
def co(cmd, *a, **k):
    if any("df_dispatch" in str(x) for x in cmd):
        return ""
    return _co(cmd, *a, **k)
d.subprocess.check_output = co
d.main()
