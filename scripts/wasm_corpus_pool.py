"""One sequential Node host per executor thread and set of VM flags."""

import json
import os
from pathlib import Path
import socket
import subprocess
from tempfile import TemporaryDirectory
import threading
import time


class Worker:
    def __init__(self, command, env):
        self.sequence = 0
        self.channel, child = socket.socketpair()
        with child:
            try:
                self.process = subprocess.Popen(command, stdin=child, stdout=child, env=env)
            except OSError:
                self.channel.close()
                raise

    def close(self, *, abort=False):
        self.channel.close()
        if not abort:
            try:
                return self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        self.process.kill()
        return self.process.wait()

    def execute(self, params, timeout):
        self.sequence += 1
        with TemporaryDirectory(prefix="wasm-run-") as directory:
            request = json.dumps([self.sequence, directory, list(map(str, params))])
            deadline = time.monotonic() + timeout
            self.channel.settimeout(timeout)
            self.channel.sendall((request + "\n").encode())
            reply = bytearray()
            while not reply.endswith(b"\n"):
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError
                self.channel.settimeout(remaining)
                chunk = self.channel.recv(128)
                if not chunk:
                    raise ValueError("Node corpus worker exited without a complete reply")
                reply.extend(chunk)
                if len(reply) > 128:
                    raise ValueError("oversized Node corpus reply")
            pair = json.loads(reply)
            if (not isinstance(pair, list) or len(pair) != 2 or
                    any(type(x) is not int for x in pair) or pair[0] != self.sequence or
                    not 0 <= pair[1] <= 255):
                raise ValueError(f"invalid Node corpus reply: {pair!r}")
            return subprocess.CompletedProcess(params, pair[1],
                                               Path(directory, "stdout").read_bytes(),
                                               Path(directory, "stderr").read_bytes())


class CorpusPool:
    def __init__(self, host):
        self.host = host
        self.local = threading.local()
        self.workers = set()
        self.lock = threading.Lock()

    def run(self, params, timeout, *, flags=(), env=None):
        # Separate processes even when only the reporting environment differs.
        key = (tuple(flags), frozenset((os.environ if env is None else env).items()))
        if not hasattr(self.local, "by_mode"):
            self.local.by_mode = {}
        by_mode = self.local.by_mode
        if key not in by_mode:
            worker = Worker(["node", "--no-warnings", *flags, self.host, "--worker"], env)
            by_mode[key] = worker
            with self.lock:
                self.workers.add(worker)
        worker = by_mode[key]
        try:
            return worker.execute(params, timeout)
        except (OSError, ValueError) as error:
            # Never retry a failed invocation. The next case gets a clean host.
            del by_mode[key]
            with self.lock:
                self.workers.remove(worker)
            worker.close(abort=True)
            if isinstance(error, TimeoutError):
                raise subprocess.TimeoutExpired(params, timeout) from error
            raise

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        # The executor has joined all threads before we reap their children.
        statuses = [worker.close(abort=exc[0] is not None) for worker in self.workers]
        if exc[0] is None and any(statuses):
            raise RuntimeError(f"Node corpus worker shutdown failed: {statuses}")
