"""Negative control of crossing.py on written records: a real run never turns it red. No qemu:
`python3 tools/machev-probe/test_crossing.py` (crossing.sh runs it first)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from crossing import A64, CALL, JUMP, RET, X86, Judge, NotMeasured  # noqa: E402

# compiled code 0x1000..0x2000: a function at 0x1000 with a call at 0x1010 and a jump at 0x1020 to the thunk at 0x5000,
# a call without a relocation at 0x1030, a `ret` at 0x1040; the entry's call instruction at 0x6000, 2 bytes
CTX, OTHER = 0x9000, 0x9800


class Image:
    landings, call_size = {0x6002}, 5
    ops = {0x1010: CALL, 0x1020: JUMP, 0x1030: CALL, 0x1040: RET, 0x1050: RET}

    def inside(self, a): return 0x1000 <= a < 0x2000
    def kind(self, a): return self.ops.get(a)
    def wants(self, a): return 0x5000 if a in (0x1010, 0x1020) else None
    def starts(self, a): return a == 0x1000
    def entry(self, a): return "beamrt_call_xentry" if a == 0x6000 else None
    def name(self, a): return "%#x" % a


def o(frm, to, back=0, ctx=CTX): return "o %x %x %x %x" % (frm, to, ctx, back)
def i(frm, to, ctx=CTX): return "i %x %x %x" % (frm, to, ctx)


ENTRY, LAND = i(0x6000, 0x1000), o(0x1040, 0x6002)
CALLED, BACK = o(0x1010, 0x5000, 0x1015), i(0x5008, 0x1015)
GOOD = [ENTRY, CALLED, BACK, LAND]
THEIRS = [i(0x6000, 0x1000, OTHER), o(0x1010, 0x5000, 0x1015, OTHER)]


def judge(lines, end="# end"):
    try:
        return Judge(Image()).run(lines + [end] * bool(end)).bad
    except NotMeasured:
        return "not measured"


def main():
    for name, lines in (
            ("one call", GOOD),
            ("a jump: the thunk returns to the caller's caller", GOOD + [ENTRY, o(0x1020, 0x5000, 0x1015), BACK, LAND]),
            ("a jump from the entry: the thunk returns to the landing, the ctx is entered again", GOOD + [ENTRY, o(0x1020, 0x5000, 0x6002), ENTRY, LAND]),
            ("a process that ends in its call, its ctx used again", GOOD + [ENTRY, CALLED, ENTRY, LAND]),
            ("two processes at once", GOOD + THEIRS + [ENTRY, CALLED, i(0x5008, 0x1015, OTHER), BACK, LAND])):
        assert judge(lines) == [], (name, judge(lines))
    for name, lines, why in (
            ("out by a call that has no relocation", [ENTRY, o(0x1030, 0x5000, 0x1035)], "no relocated call"),
            ("out to another place than the relocation's", [ENTRY, o(0x1010, 0x5004, 0x1015)], "no relocated call"),
            ("out in the middle (a signal handler)", [ENTRY, o(0x1008, 0x7000)], "no relocated call"),
            ("a `ret` to no landing", [ENTRY, o(0x1040, 0x6010)], "no relocated call"),
            ("a call that pushed another address", [ENTRY, o(0x1010, 0x5000, 0x1019)], "returns elsewhere"),
            ("a jump whose return is outside", [ENTRY, o(0x1020, 0x5000, 0x7000)], "returns elsewhere"),
            ("a call of a process never entered", [CALLED], "not in compiled code"),
            ("back behind another call", GOOD[:2] + [i(0x5008, 0x1035)], "not this process's"),
            ("back a second time", GOOD[:3] + [BACK], "not this process's"),
            ("back in another process", GOOD[:2] + [i(0x5008, 0x1015, OTHER)], "not this process's"),
            ("in where no call was made", [i(0x5008, 0x1000)], "not this process's"),
            ("in by a place that is no entry, at a symbol", GOOD + [i(0x6004, 0x1000)], "not this process's"),
            ("an entry in the middle of a function", [i(0x6000, 0x1008)], "no symbol"),
            ("an entry of a process that runs", [ENTRY, ENTRY], "is in compiled code"),
            ("a landing of a process that is in a call", GOOD[:2] + [LAND], "not in compiled code"),
            ("a landing of another process", [ENTRY, o(0x1040, 0x6002, 0, OTHER)], "not in compiled code"),
            ("a system call", [ENTRY, "s 1030 39"], "system call 39")):
        bad = judge(lines)
        assert isinstance(bad, list) and bad and why in bad[0], (name, bad)
    for name, lines, end in (("no end", GOOD, ""), ("nothing recorded", [], "# end"), ("no landing", GOOD[:3], "# end"),
                             ("a line cut short", GOOD + ["o 1010"], "# end"), ("lines after the end", GOOD + ["# end"] + GOOD, "")):
        assert judge(lines, end) == "not measured", (name, judge(lines, end))
    for arch, codes in ((X86, {"e811223344": CALL, "e911223344": JUMP, "c3": RET, "ffd6": None, "90": None, "": None}),
                        (A64, {"01000094": CALL, "ffffff97": CALL, "01000014": JUMP, "ffffff17": JUMP, "c0035fd6": RET,
                               "20003fd6": None, "20001fd6": None, "20035fd6": None, "1f2003d5": None, "": None})):
        for code, kind in codes.items():
            assert arch.kind(bytes.fromhex(code)) == kind, (arch, code)
    print("test_crossing: ok")


if __name__ == "__main__":
    main()
