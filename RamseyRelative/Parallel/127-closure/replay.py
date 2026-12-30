"""Replay in a fresh directory. Optional argument supplies the pinned Return.lean."""
from hashlib import sha256
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import os
import sys

here = Path(__file__).resolve().parent
pin = "c916d9f8913a85ffe64ab36710e451eb3e782f6a"
path = "RamseyRelative/Parallel/78-return/Return.lean"
digest = "2652cfd6b54ea034b8f9b4c5f4fe636f0065bef8f2f4e9a4ac7a550ec652dc93"


def source():
    if len(sys.argv) == 2:
        return Path(sys.argv[1]).read_bytes()
    obj = run(["git", "show", f"{pin}:{path}"], cwd=here, stdout=PIPE, stderr=PIPE)
    if obj.returncode == 0:
        return obj.stdout
    with urlopen(f"https://raw.githubusercontent.com/Drefetr/open-math-agents/{pin}/{path}") as f:
        return f.read()


with TemporaryDirectory() as tmp:
    stage = Path(tmp)
    data = source()
    if sha256(data).hexdigest() != digest:
        sys.exit("Return.lean SHA-256 mismatch")
    (stage / "Return.lean").write_bytes(data)
    upstream = here.parents[1] / "JointRepair" / "JointRepair.lean"
    (stage / upstream.name).write_bytes(upstream.read_bytes())
    for name in ("Closure.lean", "Transfer.lean"):
        (stage / name).write_bytes((here / name).read_bytes())

    def check(*args):
        print("$", *args, flush=True)
        p = run(args, cwd=stage, env=dict(os.environ, LEAN_PATH=tmp),
                stdout=PIPE, stderr=STDOUT)
        sys.stdout.buffer.write(p.stdout)
        sys.stdout.flush()
        p.check_returncode()
        return p.stdout

    print("Return.lean SHA-256 verified", digest)
    if b"version 4.33.1," not in check("lean", "--version"):
        sys.exit("Expected Lean 4.33.1")
    for mod in ("Return", "JointRepair", "Closure", "Transfer"):
        check("lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
    check("leanchecker", "-v", "--fresh", "Closure")
    check("leanchecker", "-v", "--fresh", "Transfer")
    print("PASS")
