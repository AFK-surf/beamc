#!/usr/bin/env python3
"""Keeps the modification times of unchanged sources across a CI Cargo cache (CI only).

    ci-cargo-mtime.py save    [TARGET_DIR]   after the last Cargo command, before saving the cache
    ci-cargo-mtime.py restore [TARGET_DIR]   after restoring the cache, before any Cargo command

Cargo decides that a workspace crate is fresh when none of its source files is newer than
the outputs of its last build. A checkout sets every file's mtime to the time of the
checkout, so with a restored target/ every workspace crate looked changed and was rebuilt.

`save` writes TARGET_DIR/.ci-src-manifest.json: the blob id and mtime (ns) of every tracked
file whose working-tree content is that of HEAD, and the time of the save, which is after
every output in TARGET_DIR. `restore` gives each clean tracked file whose blob id is the one
recorded its recorded mtime. Every other file (new, changed by even one byte, an older blob,
dirty in the working tree) keeps its checkout mtime, moved past the recorded save time if the
clock is behind it, so it is newer than any output in the cache and its crate is rebuilt.

`.git/HEAD` is not tracked, but crates/beamc-driver/build.rs reruns when it changes (its output,
the version, is the tag `git describe --tags --exact-match` finds, or none), and a rerun rebuilds
beamc-driver and every crate on it. `save` records its mtime and that tag; `restore` gives it the
recorded mtime when the tag is the same, so its output is the same.

A missing, unreadable or foreign manifest changes nothing (exit 0): the build is only slower.
"""
import json
import os
import subprocess
import sys
import time

MANIFEST = ".ci-src-manifest.json"
GIT_HEAD = os.path.join(".git", "HEAD")
VERSION = 1
NS = 1_000_000_000


def git(*args):
    return subprocess.run(("git",) + args, check=True, stdout=subprocess.PIPE).stdout


def tracked_blobs():
    """path -> blob id of every regular file (and symlink) in HEAD."""
    blobs = {}
    for entry in git("ls-tree", "-r", "-z", "--full-tree", "HEAD").split(b"\0"):
        if not entry:
            continue
        meta, path = entry.split(b"\t", 1)
        mode, kind, oid = meta.split(b" ")
        if kind == b"blob":
            blobs[os.fsdecode(path)] = oid.decode()
    return blobs


def dirty_paths():
    """Tracked paths whose index or working-tree content differs from HEAD."""
    out = git("status", "--porcelain=v1", "-z", "--untracked-files=no", "--no-renames")
    dirty = set()
    for entry in out.split(b"\0"):
        if len(entry) > 3:
            dirty.add(os.fsdecode(entry[3:]))
    return dirty


def exact_tag():
    """What crates/beamc-driver/build.rs reads from git: the tag on HEAD, or None."""
    out = subprocess.run(("git", "describe", "--tags", "--exact-match"),
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return out.stdout.decode().strip() if out.returncode == 0 else None


def save(target):
    blobs = tracked_blobs()
    dirty = dirty_paths()
    files = {}
    for path, oid in blobs.items():
        if path in dirty:
            continue
        try:
            st = os.lstat(path)
        except OSError:
            continue
        files[path] = [oid, st.st_mtime_ns]
    os.makedirs(target, exist_ok=True)
    data = {"version": VERSION, "saved_ns": time.time_ns(), "files": files}
    if os.path.isfile(GIT_HEAD) and not os.path.islink(GIT_HEAD):
        data["git_head"] = [exact_tag(), os.lstat(GIT_HEAD).st_mtime_ns]
    tmp = os.path.join(target, MANIFEST + ".tmp")
    with open(tmp, "w") as f:
        json.dump(data, f, separators=(",", ":"))
    os.replace(tmp, os.path.join(target, MANIFEST))
    print(f"ci-cargo-mtime: recorded {len(files)} files ({len(dirty)} dirty skipped) in {target}/{MANIFEST}")


def load(target):
    path = os.path.join(target, MANIFEST)
    try:
        with open(path) as f:
            data = json.load(f)
    except FileNotFoundError:
        return None, f"no {path}"
    except (OSError, ValueError) as exc:
        return None, f"unreadable {path}: {exc}"
    if not isinstance(data, dict) or data.get("version") != VERSION:
        return None, f"{path} is not version {VERSION}"
    files, saved_ns = data.get("files"), data.get("saved_ns")
    if not isinstance(files, dict) or not isinstance(saved_ns, int):
        return None, f"{path} is malformed"
    return data, None


def restore(target):
    data, why = load(target)
    if data is None:
        print(f"ci-cargo-mtime: {why}; leaving mtimes as checked out")
        return
    files, saved_ns = data["files"], data["saved_ns"]
    blobs = tracked_blobs()
    dirty = dirty_paths()
    # Changed files must be newer than every output in the cache, all of which predate saved_ns.
    fresh_ns = max(time.time_ns(), saved_ns + NS)
    restored = fresh = 0
    for path, oid in blobs.items():
        rec = files.get(path)
        try:
            if (path not in dirty and isinstance(rec, list) and len(rec) == 2
                    and rec[0] == oid and isinstance(rec[1], int) and rec[1] < saved_ns):
                os.utime(path, ns=(rec[1], rec[1]), follow_symlinks=False)
                restored += 1
            else:
                if os.lstat(path).st_mtime_ns < fresh_ns:
                    os.utime(path, ns=(fresh_ns, fresh_ns), follow_symlinks=False)
                fresh += 1
        except (OSError, NotImplementedError):
            # A path missing from the working tree (sparse checkout), or a symlink this platform
            # cannot set: leave it.
            continue
    head = data.get("git_head")
    head_note = "left as checked out"
    if (os.path.isfile(GIT_HEAD) and not os.path.islink(GIT_HEAD) and isinstance(head, list)
            and len(head) == 2 and isinstance(head[1], int) and head[1] < saved_ns):
        if head[0] == exact_tag():
            os.utime(GIT_HEAD, ns=(head[1], head[1]))
            head_note = "restored (same exact tag)"
        else:
            if os.lstat(GIT_HEAD).st_mtime_ns < fresh_ns:
                os.utime(GIT_HEAD, ns=(fresh_ns, fresh_ns))
            head_note = "kept fresh (exact tag changed)"
    print(f"ci-cargo-mtime: restored {restored}/{len(blobs)} unchanged files, "
          f"kept {fresh} changed/new files fresh; {GIT_HEAD} {head_note}")


def main(argv):
    if len(argv) not in (2, 3) or argv[1] not in ("save", "restore"):
        print("usage: ci-cargo-mtime.py save|restore [TARGET_DIR]", file=sys.stderr)
        return 2
    target = argv[2] if len(argv) == 3 else "target"
    if argv[1] == "save":
        save(target)
    else:
        try:
            restore(target)
        except (OSError, subprocess.CalledProcessError) as exc:
            print(f"ci-cargo-mtime: restore failed ({exc}); leaving mtimes as they are")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
