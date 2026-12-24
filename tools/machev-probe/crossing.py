#!/usr/bin/env python3
"""Where a run goes from compiled code into the runtime and back (META-RT, `LoadsImage.marks`): every transfer of control
of a whole run, on every thread (crossing.c records them under qemu), has to be one of the registered ones:

  call      a direct call or jump of the compiled code that has a relocation, to the symbol the relocation names; the
            word on the stack is where the call returns: behind it, or for a jump somewhere in the compiled code or a
            landing (that it is where the jumping function returns is not checked);
  return    from the runtime to exactly there, in the same process, once;
  entry     by the call instruction of beamrt_call_xentry or beamrt_process_trampoline, to a symbol of the object;
  landing   a `ret` of the compiled code to behind that instruction (`ReturnLanding`), by a process that was entered.

A process is told by its ctx (r15). Anything else fails: another way in or out, a return to another place or of another
process's call, a signal handler run on top of compiled code, a system call of the compiled code. What this does not
see: which event a call stands for and what it may do (rt_calls, the rows of check.py); what other threads write to the
memory of a process while it is in compiled code (PROC-FRAME); an end of the whole
instance that another thread causes while this process is in compiled code: the model has one process
(F0-ONE-PROCESS, FAILSTOP-SCOPE).

usage: crossing.py --exe <image with symbols> --map <its link map> --obj <beamc's object> [--record <file>]
       without --record: prints the plugin's arguments (the range of the compiled code)
exit: 0 all registered, 3 one is not, 2 not measured
"""
import argparse, bisect, collections, re, subprocess, sys

ENTRIES = {"beamrt_call_xentry": b"\xff\xd6", "beamrt_process_trampoline": b"\x41\xff\xd4"}  # `call rsi`, `call r12`
CALL, JUMP, RET = 0xE8, 0xE9, 0xC3


class NotMeasured(Exception):
    pass


class Judge:
    """What `image` has to answer: inside(a), byte(a), wants(a) the address the relocation of the call or jump at `a`
    asks for or None, starts(a) whether a symbol of the object is there, entry(a) which entry `a` is the call instruction of or
    None, landings the addresses behind those, name(a)."""

    def __init__(self, image):
        self.image, self.kinds, self.ended, self.bad = image, collections.Counter(), collections.Counter(), []
        self.process = {}  # ctx -> None in compiled code, else (where its call returns, the callee)

    def fail(self, why, *at):
        self.kinds["NOT REGISTERED"] += 1
        self.bad.append("%s: %s" % (why, " -> ".join(self.image.name(a) for a in at)))

    def out(self, frm, to, ctx, back):
        im, op = self.image, self.image.byte(frm)
        if op == RET and to in im.landings:
            if self.process.pop(ctx, 0) is not None:
                return self.fail("a landing of a process that is not in compiled code", frm, to)
            self.kinds["landing"] += 1
            return
        if op not in (CALL, JUMP) or im.wants(frm) != to:
            return self.fail("out by no relocated call", frm, to)
        if self.process.get(ctx, 0) is not None:
            return self.fail("a call of a process that is not in compiled code", frm, to)
        if back != frm + 5 if op == CALL else not (im.inside(back) or back in im.landings):
            return self.fail("a call that returns elsewhere", frm, to, back)
        self.kinds["call"] += 1
        self.process[ctx] = (back, to)

    def into(self, frm, to, ctx):
        im, entry = self.image, self.image.entry(frm)
        if entry:
            if not im.starts(to):
                return self.fail("an entry at no symbol", frm, to)
            was = self.process.get(ctx, 0)
            if was is None:
                return self.fail("an entry of a process that is in compiled code", frm, to)
            if was and was[0] in im.landings:
                self.kinds["landing, from the runtime (the entry's last call was a jump)"] += 1
            elif was:  # the ctx is a new process's: the one before ended in its call
                self.ended[im.name(was[1])] += 1
            self.kinds["entry by " + entry] += 1
        else:
            was = self.process.get(ctx)
            if not was or was[0] != to:
                return self.fail("a return that is not this process's call's", frm, to)
            self.kinds["return"] += 1
        self.process[ctx] = None

    def run(self, lines):
        whole = False
        for line in lines:
            if whole:
                raise NotMeasured("a line after the end")
            f = line.split()
            if f == ["#", "end"]:
                whole = True
            elif f[0] == "o" and len(f) == 5:
                self.out(*(int(x, 16) for x in f[1:]))
            elif f[0] == "i" and len(f) == 4:
                self.into(*(int(x, 16) for x in f[1:]))
            elif f[0] == "s" and len(f) == 3:
                self.fail("system call %s in compiled code" % f[2], int(f[1], 16))
            else:
                raise NotMeasured("cannot read %r" % line)
        if not whole:
            raise NotMeasured("the record has no end")
        for need in ("call", "return", "landing"):
            if not self.kinds[need] and not self.bad:
                raise NotMeasured("no %s in the whole run" % need)
        return self


def tool(*a):
    return subprocess.run(a, stdout=subprocess.PIPE, text=True, check=True).stdout


class Image:
    def __init__(self, exe, mapfile, obj):
        with open(exe, "rb") as f:
            self.bytes = f.read()
        self.loads = []
        for l in tool("readelf", "-lW", exe).splitlines():
            p = l.split()
            if p[:1] == ["LOAD"]:
                self.loads.append((int(p[2], 16), int(p[1], 16), int(p[4], 16), "E" in "".join(p[6:-1])))
        self.code = min(v for v, _, _, x in self.loads if x)
        with open(mapfile, errors="replace") as f:
            text = [m for m in (re.match(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+\S+\.beamc\.o:\(\.text\)", l) for l in f) if m]
        if len(text) != 1:
            raise NotMeasured("the map has %d .text of beamc's object" % len(text))
        self.lo = int(text[0].group(1), 16)
        end = self.lo + int(text[0].group(2), 16)
        self.symbols = sorted((int(p[0], 16), p[2]) for p in (l.split() for l in tool("nm", exe).splitlines()) if len(p) == 3 and p[1] in "tTwW")
        self.addresses = [a for a, _ in self.symbols]
        self.at = {}
        for a, n in self.symbols:
            self.at.setdefault(n, set()).add(a)
        # behind the compiled code the object has the driver's entry glue, `main` first: not compiled Erlang
        self.hi = self.one("main")
        behind = [n for a, n in self.symbols if self.hi <= a < end and n.startswith("beam_")]
        if not self.lo < self.hi < end or behind:
            raise NotMeasured("main is not behind the compiled code (%r)" % behind[:3])
        self.relocs, section = {}, None
        for l in tool("readelf", "-rW", obj).splitlines():
            m = re.match(r"Relocation section '([^']+)'", l)
            section = m.group(1) if m else section
            p = l.split()
            if section == ".rela.text" and len(p) == 7 and p[2] in ("R_X86_64_PLT32", "R_X86_64_PC32") and p[5:] == ["-", "4"]:
                self.relocs[self.lo + int(p[0], 16)] = p[4]
        self.calls = {}
        for n, op in ENTRIES.items():
            a = self.one(n)
            i = self.read(a, 64).find(op)
            if i < 0:
                raise NotMeasured("%s has no call instruction where it is looked for" % n)
            self.calls[a + i] = (n, a + i + len(op))
        self.landings = {after for _, after in self.calls.values()}

    def one(self, name):
        if len(self.at.get(name, ())) != 1:
            raise NotMeasured("the image has %d symbols %s" % (len(self.at.get(name, ())), name))
        return next(iter(self.at[name]))

    def read(self, a, n):
        for v, o, s, _ in self.loads:
            if v <= a and a + n <= v + s:
                return self.bytes[o + a - v:o + a - v + n]
        return b""

    def inside(self, a):
        return self.lo <= a < self.hi

    def byte(self, a):
        return (self.read(a, 1) or b"\0")[0]

    def wants(self, a):
        name = self.relocs.get(a + 1)
        return self.one(name) if name else None

    def starts(self, a):
        i = bisect.bisect_left(self.addresses, a)
        return self.inside(a) and i < len(self.addresses) and self.addresses[i] == a

    def entry(self, a):
        return self.calls.get(a, (None,))[0]

    def name(self, a):
        i = bisect.bisect_right(self.addresses, a) - 1
        return "%s+%#x" % (self.symbols[i][1], a - self.addresses[i]) if i >= 0 and a - self.addresses[i] < 1 << 20 else "%#x" % a


def main():
    ap = argparse.ArgumentParser()
    for a in ("--exe", "--map", "--obj"):
        ap.add_argument(a, required=True)
    ap.add_argument("--record")
    args = ap.parse_args()
    try:
        image = Image(args.exe, args.map, args.obj)
        if not args.record:
            print("code=%#x,lo=%#x,hi=%#x" % (image.code, image.lo, image.hi))
            return 0
        with open(args.record) as f:
            judge = Judge(image).run(f)
    except NotMeasured as e:
        print("crossing.py: not measured: %s" % e)
        return 2
    for kind, n in sorted(judge.kinds.items()):
        print("%9d  %s" % (n, kind))
    if judge.ended:
        print("processes that ended in a call, seen when their ctx was used again: " + ", ".join("%s %d" % (n.split("+")[0], c) for n, c in judge.ended.most_common()))
    for why, n in collections.Counter(judge.bad).most_common(20):
        print("FAIL %d x %s" % (n, why))
    return 3 if judge.bad else 0


if __name__ == "__main__":
    sys.exit(main())
