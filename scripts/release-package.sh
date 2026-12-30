#!/usr/bin/env bash
# Release packaging shared by .github/workflows/release.yml. Two builds of one commit were observed
# to give the same bytes when they also share the stable toolchain version, the runner image (gzip
# output depends on its zlib) and the version input (it is compiled into beamc): a dry-run compared
# with a tag build must be given the tag's version.
#
#   release-package.sh strip-bitcode <libbeamrt.a>...
#       Removes the LLVM bitcode rustc embeds in every object (ELF/Wasm `.llvmbc`/`.llvmcmd`,
#       Mach-O `__LLVM,__bitcode`/`__LLVM,__cmdline`), in place, then checks none is left.
#       No consumer reads it: beamc links programs against the archive without LTO. LLVM does not
#       emit it deterministically (the incoming order of a phi can change between two builds of
#       the same source while the machine code stays identical), and it is over half the archive.
#
#   release-package.sh tar <dir> <entry> <out.tar.gz>
#       Archives <dir>/<entry> with sorted names, mtime $SOURCE_DATE_EPOCH, owner 0:0 with no
#       names, modes 0755/0644 (executable bit kept) and a gzip header with no name or time.
#
# Both need SOURCE_DATE_EPOCH (the release workflow sets it to the commit time) so that C
# dependencies' __DATE__/__TIME__ and the archive timestamps come from the commit, not the clock.
set -euo pipefail

: "${SOURCE_DATE_EPOCH:?set SOURCE_DATE_EPOCH (the commit time) before packaging}"

# A tool of the `llvm-tools` component (it brings the libLLVM the tools link).
llvm_tool() {
    local host
    host=$(rustc -vV | awk '/^host:/ { print $2 }')
    printf '%s/lib/rustlib/%s/bin/%s\n' "$(rustc --print sysroot)" "${host}" "$1"
}

case "${1:-}" in
    strip-bitcode)
        shift
        [ "$#" -gt 0 ] || { echo "usage: $0 strip-bitcode <archive>..." >&2; exit 2; }
        objcopy=$(llvm_tool llvm-objcopy)
        objdump=$(llvm_tool llvm-objdump)
        for archive do
            before=$(wc -c < "${archive}")
            "${objcopy}" \
                --remove-section=.llvmbc --remove-section=.llvmcmd \
                --remove-section=__LLVM,__bitcode --remove-section=__LLVM,__cmdline \
                "${archive}"
            # Checked by section name in every member's section table (llvm-objdump fails on a
            # member it cannot read, which stops the release too).
            sections=$("${objdump}" -h "${archive}")
            if grep -qE '^ *[0-9]+ (\.llvmbc|\.llvmcmd|__bitcode|__cmdline) ' <<<"${sections}"; then
                echo "${archive}: embedded LLVM bitcode left after stripping" >&2
                exit 1
            fi
            after=$(wc -c < "${archive}")
            printf '%s: %s -> %s bytes\n' "${archive}" "${before}" "${after}"
        done
        ;;
    tar)
        [ "$#" -eq 4 ] || { echo "usage: $0 tar <dir> <entry> <out.tar.gz>" >&2; exit 2; }
        python3 -I - "$2" "$3" "$4" "${SOURCE_DATE_EPOCH}" <<'EOF'
import gzip, os, sys, tarfile

root, entry, out, epoch = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])

paths = [entry]
for dirpath, dirnames, filenames in os.walk(os.path.join(root, entry)):
    rel = os.path.relpath(dirpath, root)
    paths.extend(os.path.join(rel, n) for n in dirnames + filenames)
paths.sort()

def info(rel):
    t = tarfile.TarInfo(rel.replace(os.sep, "/"))
    full = os.path.join(root, rel)
    st = os.lstat(full)
    if os.path.islink(full):
        t.type, t.linkname, t.mode = tarfile.SYMTYPE, os.readlink(full), 0o777
    elif os.path.isdir(full):
        t.type, t.mode = tarfile.DIRTYPE, 0o755
    elif os.path.isfile(full):
        t.size, t.mode = st.st_size, 0o755 if st.st_mode & 0o111 else 0o644
    else:
        sys.exit(f"{full}: not a file, directory or symlink")
    t.mtime, t.uid, t.gid, t.uname, t.gname = epoch, 0, 0, "", ""
    return t

with open(out, "wb") as raw:
    with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.GNU_FORMAT) as tar:
            for rel in paths:
                t = info(rel)
                if t.isreg():
                    with open(os.path.join(root, rel), "rb") as f:
                        tar.addfile(t, f)
                else:
                    tar.addfile(t)
EOF
        ;;
    *)
        echo "usage: $0 strip-bitcode <archive>... | tar <dir> <entry> <out.tar.gz>" >&2
        exit 2
        ;;
esac
