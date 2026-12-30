#!/usr/bin/env python3
"""No Rust function keeps the address of a thread local over a switch.

A process that gives up its thread (`beamrt_ctx_switch_out`) may go on in another. LLVM takes the
address of a thread local once in a function and uses it again after any call, so where that call
switches, what is read then is the first thread's. The sources do not show it: a `yield_now` that is
inlined beside a read of `ACTIVE` is enough.

This reads the machine code of the archive programs link (`libbeamrt.a`). A function fails if, from an
instruction that takes the address of a thread local, one of its calls that may switch and return is
reached. The way out is to take the address in a function of its own, `#[inline(never)]`.

A call may switch if it leads to `beamrt_ctx_switch_out` by calls that name their target, at the call or
where the function loads it into the register it calls, or to a builtin called by the pointer in its
table. Not seen: calls by a pointer that comes from elsewhere, and a function that returns such an
address to its caller. (`LocalKey::with` lets no reference out, so that takes a raw pointer:
`bif_ext::Scratch` has one, for as long as a builtin of `ets` runs.) And of a test build only an
optimized one shows anything: without that, the address is taken anew each time.

usage: check-switch-tls.py [--list] <archive or object>...  |  check-switch-tls.py --self-test
"""
import collections
import os
import re
import subprocess
import sys

SWITCH = "beamrt_ctx_switch_out"
# These call a builtin by the pointer in its table (`BifEntry::f`).
BY_POINTER = re.compile(r"3bif(?:10call_entry|10gated_call|4call)$")
# (function, what it calls) that is looked at and right:
ALLOWED = [
    # It looks a function up in the thread's cache and, if that is a builtin, calls it last of all: what
    # is left then is to return.
    (re.compile(r"7exports12resolve_call$"), re.compile(r"7exports13run_bif_xregs$|3bif(?:10call_entry|4call)$")),
]
# Known to switch and come back: if one is not found, it is this script that does not see.
MUST_REACH = ["beamrt_call_bif", "beamrt_recv_wait"]

SYMBOL = re.compile(r"^([0-9a-f]+) (.{7}) (\S+)\s.*?(\S+)$")
SECTION = re.compile(r"^Disassembly of section (.+):$")
FUNCTION = re.compile(r"^([0-9a-f]+) <(.+)>:$")
LINE = re.compile(r"^\s*([0-9a-f]+):\s+(.*)$")
RELOCATION = re.compile(r"^(R_\w+|ARM64_RELOC_\w+)\s+(\S+)")
CALL = re.compile(r"(?:callq?|blr?\w*)\s")
JUMP = re.compile(r"(?:jmpq?|br?|bra\w+)\s")
BRANCH = re.compile(r"(?:j[a-z]+|b\.\w+|cbn?z|tbn?z)\s")
END = re.compile(r"(?:retq?|ud2|udf|brk|hlt)\b")
THREAD_LOCAL = re.compile(r"TLV|TPOFF|TLSGD|TLSLD|TLSDESC|TLSLE|TLSIE|DTPOFF")
THREAD_REGISTER = re.compile(r"%fs:|tpidr", re.I)
LOCAL_LABEL = re.compile(r"^(?:ltmp|\.?L|\$)")
REGISTER = re.compile(r"%\w+|\b[xw]\d+\b")
WIDTH = re.compile(r"^%(?:e([a-z]{2})|(r\d+)[dwb])$|^w(\d+)$")
# What a call leaves as it was.
KEPT = re.compile(r"%(?:rbx|rbp|r1[2-5])$|x(?:19|2\d)$")
TO = re.compile(r"\s(?:0x)?([0-9a-f]+)\s+<([^>+]+)(?:\+(?:0x)?[0-9a-f]+)?>")


def symbol(name):
    name = re.sub(r"[-+]0x[0-9a-f]+$", "", name)
    return re.sub(r"^\.text\.(?:unlikely\.|hot\.)?", "", name)


def functions(lines):
    """Of the output of `objdump -tdr`: `[(names, [(address, instruction, [(relocation, symbol)])])]`.

    One address may have many symbols. The code there is shown under one of them, which may be a label of
    the assembler, and called by any: all but the labels are its names, and `symbol` is the first."""
    found, code, section, named = [], None, None, collections.defaultdict(list)
    for line in lines:
        if match := FUNCTION.match(line):
            names = named[section, int(match[1], 16)]
            if not names and not (code is not None and LOCAL_LABEL.match(match[2])):
                names = [symbol(match[2])]
            if names:
                code = []
                found.append((names, code))
        elif "file format" in line:
            code, section = None, None
            named.clear()
        elif match := SECTION.match(line):
            code, section = None, match[1]
        elif code is None:
            # (`d`: a section's own symbol, or one to debug by.)
            if (match := SYMBOL.match(line)) and "d" not in match[2] and not LOCAL_LABEL.match(match[4]):
                names = named[match[3], int(match[1], 16)]
                if (name := symbol(match[4])) not in names:
                    names.append(name)
        elif match := LINE.match(line):
            if relocation := RELOCATION.match(match[2]):
                if code:
                    code[-1][2].append((relocation[1], symbol(relocation[2])))
            else:
                code.append((int(match[1], 16), match[2], []))
    first = {name: names[0] for names, _ in found for name in names[1:]}
    for _, code in found:
        for _, _, relocations in code:
            relocations[:] = [(kind, first.get(name, name)) for kind, name in relocations]
    return found


def called(code, flow, indirect, callee):
    """Those of the `indirect` calls that may call `callee`, whose address this function has put in a
    register. One that lay on the stack for a while may be any that did."""
    aside, found, before = frozenset(), set(), None
    while before != aside:
        before = aside
        at, todo = [None] * len(code), [0]
        at[0] = {}
        while todo:
            i = todo.pop()
            _, text, relocations = code[i]
            text = re.split(r"#|\s;|//|\s<", text)[0]
            operands = [WIDTH.sub(wide, o) for o in REGISTER.findall(text)]
            x86, held = "%" in text, dict(at[i])
            stack = re.search(r"\(%r[sb]p\)|\[(?:sp|x29)", text)
            if i in indirect:
                of = aside if stack else held.get(operands[0], ()) if operands else ()
                found |= {i} if of else set()
            if CALL.match(text + " "):
                held = {r: names for r, names in held.items() if KEPT.match(r)}
            elif operands:
                stores = text.startswith("st") or x86 and not re.search(r"%\w+\s*$", text)
                if stores:
                    if stack:
                        aside = aside.union(*(held.get(r, ()) for r in operands))
                elif not re.match(r"cmp|test|tst|cmn|push|j|b|cb|tb|ret|nop", text):
                    into = operands[-1:] if x86 else operands[: 2 if text.startswith("ldp") else 1]
                    named = frozenset(name for _, name in relocations if name == callee)
                    if re.match(r"(?:ld|mov).*", text) and stack:
                        named |= aside
                    # The address may be made in steps, of itself, and one of two may be chosen.
                    if re.match(r"movq?\s|add|cmov|csel|ldr\s+x\d+, \[x\d+\]?", text) and (named or not re.search(r"[(\[]", text)):
                        named = named.union(*(held.get(r, ()) for r in (operands[:-1] if x86 else operands[1:])))
                        named |= held.get(into[0], frozenset()) if text.startswith("cmov") else frozenset()
                    for r in into:
                        held[r] = named
            for k in flow[i] if flow[i] is not None else range(len(code)):
                old = at[k]
                new = dict(held) if old is None else {r: old.get(r, frozenset()) | held.get(r, frozenset()) for r in old.keys() | held.keys()}
                new = {r: names for r, names in new.items() if names}
                if new != old:
                    at[k] = new
                    todo.append(k)
    return sorted(found)


def wide(match):
    return f"%r{match[1]}" if match[1] else f"%{match[2]}" if match[2] else f"x{match[3]}"


class Flow:
    """What one function calls, and where control goes in it."""

    def __init__(self, names, code):
        self.name, self.names, self.code, self.calls, self.takes = names[0], names, code, [], []
        self.next = [[] for _ in code]
        self.leaves = False
        at = {address: i for i, (address, _, _) in enumerate(code)}
        self.indirect = set()
        for i, (_, text, relocations) in enumerate(code):
            if THREAD_REGISTER.search(text) or any(THREAD_LOCAL.search(kind) for kind, _ in relocations):
                self.takes.append(i)
            text += " "
            call, jump, branch = CALL.match(text), JUMP.match(text), BRANCH.match(text)
            inside = outside = None
            if call or jump or branch:
                if relocations:
                    outside = relocations[0][1]
                elif to := TO.search(text):
                    if LOCAL_LABEL.match(to[2]) or symbol(to[2]) in names:
                        inside = at.get(int(to[1], 16))
                    else:
                        outside = symbol(to[2])
            if END.match(text):
                self.leaves |= text.startswith("ret")
                continue
            if outside:
                self.calls.append((i, outside))
            elif (call or jump) and inside is None:
                self.indirect.add(i)
            if not jump and i + 1 < len(code):
                self.next[i].append(i + 1)
            if call:
                continue
            if inside is not None:
                self.next[i].append(inside)
            elif jump and not outside:
                # A table of jumps, or a function by its pointer: to anywhere in this one.
                self.next[i] = None
            self.leaves |= bool(outside) or self.next[i] is None

    def after(self, start):
        seen, todo = set(), list(start)
        while todo:
            to = self.next[todo.pop()]
            if to is None:
                return set(range(len(self.next)))
            todo += (new := [i for i in to if i not in seen])
            seen.update(new)
        return seen


def check(lines):
    """The functions that may switch, those of them that take an address, and those that keep one."""
    flows = [Flow(names, code) for names, code in functions(lines)]
    returning = {flow.name for flow in flows if flow.leaves}
    never = {flow.name for flow in flows} - returning
    callers, naming = collections.defaultdict(set), collections.defaultdict(list)
    for flow in flows:
        if flow.indirect:
            for name in {name for _, _, relocations in flow.code for _, name in relocations}:
                naming[name].append(flow)
        for i, callee in flow.calls:
            callers[callee].add(flow.name)
            if callee in never:
                flow.next[i] = []
    todo = {flow.name for flow in flows if any(name.lstrip("_") == SWITCH for name in flow.names)}
    if not todo:
        sys.exit(f"check-switch-tls: {SWITCH} is not in the code")
    todo = list(todo | {flow.name for flow in flows if any(map(BY_POINTER.search, flow.names))})
    switching = set(todo)
    while todo:
        name = todo.pop()
        for flow in naming[name]:
            if by_register := called(flow.code, flow.next, flow.indirect, name):
                flow.calls += [(i, name) for i in by_register]
                callers[name].add(flow.name)
        new = callers[name] - switching
        switching |= new
        todo += new
    taking = [flow for flow in flows if flow.name in switching and flow.takes]
    kept = []
    for flow in taking:
        # (From a call that does not return, control goes nowhere.)
        calls = [(i, callee) for i, callee in flow.calls if callee in switching and flow.next[i]]
        calls = [(i, callee) for i, callee in calls if not any(f.search(flow.name) and c.search(callee) for f, c in ALLOWED)]
        locals_, over = set(), set()
        for take in flow.takes:
            after = flow.after([take])
            if reached := {callee for i, callee in calls if i in after}:
                over |= reached
                locals_ |= {name for kind, name in flow.code[take][2] if THREAD_LOCAL.search(kind)} or {"some"}
        if over:
            kept.append((flow.name, sorted(locals_), sorted(over)))
    switching = {name for flow in flows if flow.name in switching for name in flow.names}
    return len(flows), switching, [flow.name for flow in taking], kept


def self_test():
    def code(body, name="f"):
        rows = [f"0000000000000000 <{name}>:"]
        for i, text in enumerate(body):
            text, _, relocation = text.partition(" @ ")
            rows.append(f"{4 * i:8x}: \t{text}")
            if relocation:
                rows.append(f"\t\t{4 * i:016x}:  {relocation}")
        return rows

    x86 = "leaq (%rip), %rdi @ R_X86_64_TLSGD x-0x4", "callq 0x5 <f+0x5> @ R_X86_64_PLT32 g-0x4"
    arm = "adrp x0, 0x0 @ ARM64_RELOC_TLVP_LOAD_PAGE21 _x$tlv$init", "bl 0x0 <ltmp0> @ ARM64_RELOC_BRANCH26 g"
    g = code([f"bl 0x0 <g> @ R_AARCH64_CALL26 {SWITCH}", "ret"], "g") + code(["ret"], SWITCH)
    # By a register that has the address: the call after the loads.
    x86_loaded = "movq (%rip), %r14 @ R_X86_64_REX_GOTPCRELX g-0x4", "callq *%r14"
    arm_loaded = "ldr x20, [x8] @ R_AARCH64_LD64_GOT_LO12_NC g", "blr x20"
    for (take, _), (load, call) in ((x86, x86_loaded), (arm, arm_loaded)):
        assert check(code([load, take, call, "ret"]) + g)[3]
        assert not check(code([load, call, take, "ret"]) + g)[3]
        assert not check(code([load.replace("r14", "r15").replace("x20", "x21"), take, call, "ret"]) + g)[3]
    # Not one that the register no longer has, or that is only passed on.
    assert not check(code([x86_loaded[0], x86[0], "movq (%rax), %r14", "callq *%r14", "ret"]) + g)[3]
    assert not check(code([x86_loaded[0], x86[0], "movq %r14, 0x8(%rdi)", "callq *%rbx", "ret"]) + g)[3]
    aside = "movq (%rip), %rax @ R_X86_64_REX_GOTPCRELX g-0x4", "movq %rax, 0x8(%rsp)", x86[0], "callq *0x8(%rsp)", "ret"
    assert check(code(aside) + g)[3]
    parts = "adrp x8, 0x0 @ ARM64_RELOC_PAGE21 g", "add x8, x8, #0x0 @ ARM64_RELOC_PAGEOFF12 g", "mov x19, x8", arm[0], "blr x19", "ret"
    assert check(code(parts) + g)[3]
    copied = "movq (%rip), %rax @ R_X86_64_REX_GOTPCRELX g-0x4", "movq %rax, %r14", x86[0], "callq *%r14", "ret"
    assert check(code(copied) + g)[3]
    for take, call in (x86, arm):
        for body, bad in [
            ([take, call, "ret"], True),
            ([call, take, "ret"], False),
            # Round a loop, and by a branch.
            ([call, take, "b.ne 0x0 <f>", "ret"], True),
            ([take, "je 0x10 <f+0x10>", "nop", "ret", call, "ret"], True),
            (["je 0xc <f+0xc>", take, "ret", call, "ret"], False),
            # Of a jump by a register nothing is known; the last call of all is no more a use.
            ([take, "br x8", "ret", call, "ret"], True),
            ([take, "b 0x0 <g> @ R_AARCH64_JUMP26 g"], False),
            (["nop", call, "ret"], False),
        ]:
            assert bool(check(code(body) + g)[3]) == bad, body
        # What is called has another name too, or is shown under a label, or both: and so has a builtin's call.
        symbols = lambda *names: [f"{0:016x} g     F .text\t{4:016x} {name}" for name in names]
        text = ["a.o:     file format elf64", "SYMBOL TABLE:"]
        section = lambda name: [f"Disassembly of section {name}:"]
        switch = section(".text.s") + code(["ret"], SWITCH)
        switches = f"bl 0x0 <g> @ R_AARCH64_CALL26 {SWITCH}", "ret"
        for shown, names, body in [
            ("h", ["h", "g"], switches),
            ("ltmp0", ["ltmp0", "$x", "g"], switches),
            ("ltmp0", ["ltmp0", "h", "g"], switches),
            ("ltmp0", ["ltmp0", "3bif10call_entry"], ["ret"]),
        ]:
            also = text + symbols(*names) + section(".text") + code(body, shown) + switch
            for (after, bad) in [([take, call, "ret"], True), ([call, take, "ret"], False)]:
                caller = [line.replace(" g", f" {names[-1]}") for line in code(after)]
                assert bool(check(caller + also)[3]) == bad, (shown, names, after)
        # One that never returns.
        ends = code([f"bl 0x0 <g> @ R_AARCH64_CALL26 {SWITCH}", "brk #0x1"], "g") + code(["ret"], SWITCH)
        assert not check(code([take, call, "ret"]) + ends)[3]
    print("check-switch-tls: self-test OK")


def main(args):
    if args == ["--self-test"]:
        return self_test()
    listed = args[:1] == ["--list"]
    if not (files := args[listed:]):
        sys.exit(__doc__)
    tool = os.environ.get("OBJDUMP", "objdump")
    with subprocess.Popen([tool, "-tdr", "--no-show-raw-insn", *files], stdout=subprocess.PIPE, text=True, errors="replace") as dump:
        count, switching, taking, kept = check(line.rstrip() for line in dump.stdout)
    if dump.returncode:
        sys.exit(f"check-switch-tls: {tool} failed ({dump.returncode})")
    if missing := [name for name in MUST_REACH if not {name, "_" + name} & switching]:
        sys.exit(f"check-switch-tls: {missing} not found to switch")
    if listed:
        print(*(f"switches: {name}" for name in sorted(switching)), *(f"takes an address: {name}" for name in taking), sep="\n")
    for name, locals_, over in kept:
        print(f"::error::{name} takes the address of a thread local ({', '.join(locals_)}) and then calls {', '.join(over)}, which may switch")
    print(f"check-switch-tls: {count} functions, {len(switching)} may switch, {len(taking)} of them take an address, {len(kept)} keep it")
    return 1 if kept else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
