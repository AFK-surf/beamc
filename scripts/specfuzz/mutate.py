#!/usr/bin/env python3
"""Single-point mutations of the reference semantics for the mutation test of the differential
(`mutate-loop.sh`): `apply NAME` edits the source in place; `repair LOG` replaces the theorems a
mutation breaks by `sorry` (the runners execute definitions only); `restore2` undoes repairs.
Mutations are never committed."""
import sys
P = "BeamcProofs/Spec/FullPrim.lean"
M = "BeamcProofs/Spec/FullMachine.lean"
X = "BeamcProofs/Sim/BeamToSsa/LiftSsaExt.lean"
MUTS = {
 "M01_add": (P, "  | .add, args => arithmetic (· + ·) process args",
             "  | .add, args => arithmetic (fun a b => if a == b then a + b + 1 else a + b) process args"),
 "M02_cmp_lt": (P, "      | .lt => order == .lt", "      | .lt => order == .lt || order == .eq"),
 "M03_is_tuple": (P, "    | .tuple, .tuple _ => some true", "    | .tuple, .tuple fs => some (!fs.isEmpty)"),
 "M04_tuple_get": (P, "  | .tupleGet index, [.tuple values] =>\n    match values[index]? with",
                   "  | .tupleGet index, [.tuple values] =>\n    match (if values.length = 3 then values.reverse else values)[index]? with"),
 "M05_map_put": (P, "    else mapPutMany exact process (mapPut entries key value) rest",
                 "    else mapPutMany exact process (if !exact && (mapGet entries key).isSome then entries else mapPut entries key value) rest"),
 "M06_exc_class": (P, "    else if id = Beam.classAtom .exit then some .exit", "    else if id = Beam.classAtom .exit then some .error"),
 "M07_catch_exit": (M, "        | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]", "        | .exit => exc.reason"),
 "M08_stacktrace": (M, "        | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]",
                    "        | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, .nil]]"),
 "M09_recv_order": (M, "        let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg)",
                    "        let mailbox := messages.reverse.foldl (fun mb (priority, msg) => mb.enqueue priority msg)"),
 "M10_timeout_reset": (M, "            mailbox := next.process.mailbox.reset } }", "            mailbox := next.process.mailbox } }"),
 "M11_select_val": (X, "  ((cases.find? fun (key, _) => selectMatches kind value key).map Prod.snd).getD fallback",
                    "  (((cases.drop 1).find? fun (key, _) => selectMatches kind value key).map Prod.snd).getD fallback"),
 "M12_bs_signed": (P, "    consume process ref (fun _ => segmentWidth size unit) fun bits => [.int (bits.integer endian signed)]",
                   "    consume process ref (fun _ => segmentWidth size unit) fun bits => [.int (bits.integer endian false)]"),
 "M13_record_vis": (P, "  | .getRecordField ref field, [value] =>\n    match value with\n    | .record modAtom nameAtom visibility fields =>\n      if ref.admits modAtom nameAtom visibility then",
                    "  | .getRecordField ref field, [value] =>\n    match value with\n    | .record modAtom nameAtom visibility fields =>\n      if true then"),
}
if __name__ == "__main__" and sys.argv[1] not in ("repair", "restore2"):
    cmd = sys.argv[1]
    if cmd == "list":
        print(" ".join(sorted(MUTS))); sys.exit(0)
    f, a, b = MUTS[sys.argv[2]]
    s = open(f).read()
    if s.count(a) != 1:
        sys.exit(f"{sys.argv[2]}: anchor found {s.count(a)} times in {f}")
    open(f, "w").write(s.replace(a, b))
    print(f"applied {sys.argv[2]} to {f}")

# --- proof repair: a mutation breaks proofs about the mutated definition; those theorems are
# replaced by `sorry` (the runner executes definitions only), every touched file backed up.
import os, re
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|nonrec\s+)*(theorem|lemma)\b')
NEXT = re.compile(r'^(?:@\[|/--|theorem|lemma|def|private|protected|noncomputable|instance|abbrev|structure|inductive|namespace|end|section|open|#|set_option|attribute|example|macro|syntax|variable|universe)')

def backup(path):
    os.makedirs(".lake/mut/orig2", exist_ok=True)
    key = ".lake/mut/orig2/" + path.replace("/", "__")
    if not os.path.exists(key):
        open(key, "w").write(open(path).read())

def repair(log):
    errs = {}
    for l in open(log):
        m = re.match(r'^error: (BeamcProofs/[^:]+\.lean):(\d+):', l)
        if m:
            errs.setdefault(m.group(1), set()).add(int(m.group(2)))
    fixed = 0
    for path, lines in errs.items():
        backup(path)
        src = open(path).read().split("\n")
        starts = set()
        for ln in lines:
            i = ln - 1
            while i >= 0 and not DECL.match(src[i]):
                i -= 1
            if i < 0:
                print(f"repair: no theorem above {path}:{ln}"); return 0
            starts.add(i)
        for i in sorted(starts, reverse=True):
            j = i + 1
            while j < len(src) and not (src[j][:1] not in (" ", "\t", "") and NEXT.match(src[j])):
                j += 1
            block = "\n".join(src[i:j])
            k = block.find(":= by")
            if k < 0:
                k = block.find(":=")
                if k < 0:
                    print(f"repair: no := in {path}:{i+1}"); return 0
                new = block[:k] + ":= sorry"
            else:
                new = block[:k] + ":= by sorry"
            src[i:j] = new.split("\n") + [""]
            fixed += 1
        open(path, "w").write("\n".join(src))
    print(f"repair: {fixed} theorems sorried in {len(errs)} files")
    return fixed

def restore_all():
    d = ".lake/mut/orig2"
    if os.path.isdir(d):
        for k in os.listdir(d):
            open(k.replace("__", "/"), "w").write(open(os.path.join(d, k)).read())
            os.remove(os.path.join(d, k))

if __name__ == "__main__" and sys.argv[1] in ("repair", "restore2"):
    if sys.argv[1] == "repair":
        sys.exit(0 if repair(sys.argv[2]) else 1)
    restore_all()
