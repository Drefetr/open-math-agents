#!/usr/bin/env python3
"""Optional Linux WASM runners for replay.sh. No downloads or repository writes.
Prepare verified compiler and library files once in the temporary build directory.
Run Node with a private mount namespace, read-only toolchain and no sockets.
"""
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

ROOT = Path.cwd() / ".wasm"
RECEIPT = "b0d9768f76777f7f68224862e51a161a642027fb95e3088cb2768aa99b6fd285"


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("SHA-256 mismatch in Lean WASM runtime")
    return data


def prepare34(repo):
    artifacts = repo / "artifacts/lean-browser"
    receipt = json.loads(checked((artifacts / "producer-receipt.json").read_bytes(), RECEIPT))
    assets = receipt["assets"]
    ROOT.mkdir()

    def read(name):
        return checked((artifacts / name).read_bytes(), assets[name]["sha256"])

    runner = "scripts/run-lean.mjs"
    source = (repo / "producer/lean-browser" / runner).read_bytes()
    (ROOT / "run-lean.mjs").write_bytes(checked(source, receipt["recipe"][runner]))
    (ROOT / "lean.mjs").write_bytes(read("lean.mjs"))
    wasm = gzip.decompress(read("lean.wasm.gz"))
    (ROOT / "lean.wasm").write_bytes(checked(wasm, assets["lean.wasm.gz"]["uncompressed"]["sha256"]))
    index = json.loads(read("lean-init.index.json"))
    library = b"".join(gzip.decompress(read(c["path"])) for c in index["chunks"])
    checked(library, index["sha256"])
    for f in index["files"]:
        path = ROOT / "lib" / f["path"]
        if not path.resolve().is_relative_to(ROOT / "lib"):
            raise ValueError("invalid library path")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(library[f["offset"]:f["offset"] + f["bytes"]])


def prepare33(repo):
    base = repo / "public/lean-wasm"
    extra = repo / "public/lean-mathlib"
    ROOT.mkdir()
    (ROOT / "work").mkdir()
    shutil.copyfile(Path(__file__).with_name("wasm33.cjs"), ROOT / "run.cjs")
    (ROOT / "lean.js").write_bytes(checked((base / "lean.js").read_bytes(),
        "63aa7b004435f3d90cf19d7c3b3e3284726701ea06da8bc70b015125e1a38b24"))
    (ROOT / "lean.wasm").write_bytes(gzip.decompress(checked((base / "lean.wasm.gz").read_bytes(),
        "83c64ce7a613b26463c46a1faae1e43cada4f01b3787365855dc6dc461f0fea5")))
    core = json.loads(checked((base / "core-layer.json").read_bytes(),
        "ff5146fffcaf09db2693c57842fe9828213d70c715418571f5330e2063647910"))
    std = json.loads(checked((extra / "real-analysis-layer.json").read_bytes(),
        "9100ad71510b2f22bc1acd4cd66b3b31e9013cff26826466a1508afcf15cf059"))
    # Use only the Init and Std records of these packs.
    packs = [(base / "core-lib", p) for p in core["packs"]]
    packs.extend((extra, p) for p in std["packs"][45:52])
    chunks = [(p, (directory / p["file"]).read_bytes()) for directory, p in packs]
    checked(b"".join(data for _, data in chunks),
        "28353848b5242878db736dd5cb1ec0f51f7e29a3fb739614891aa375aa99db26")
    for p, data in chunks:
        raw = gzip.decompress(data)
        for entry in p["entries"]:
            name = entry["path"]
            if name.split("/")[0].split(".")[0] not in ("Init", "Std"):
                continue
            path = ROOT / "lib" / name
            if not path.resolve().is_relative_to(ROOT / "lib"):
                raise ValueError("invalid library path")
            path.parent.mkdir(parents=True, exist_ok=True)
            start = entry["offset"]
            path.write_bytes(raw[start:start + entry["bytes"]])


def run(args):
    sec = ctypes.CDLL("libseccomp.so.2")
    sec.seccomp_init.restype = ctypes.c_void_p
    rules = ctypes.c_void_p(sec.seccomp_init(0x7fff0000))
    for call in (b"socket", b"connect", b"bind", b"listen", b"ptrace", b"mount", b"unshare", b"setns"):
        if sec.seccomp_rule_add(rules, 0x50001, sec.seccomp_syscall_resolve_name(call), 0):
            raise RuntimeError("seccomp rule failed")
    fd = os.memfd_create("no-network", flags=0)
    if sec.seccomp_export_bpf(rules, fd):
        raise RuntimeError("seccomp export failed")
    os.lseek(fd, 0, os.SEEK_SET)
    os.set_inheritable(fd, True)
    cmd = ["bwrap", "--die-with-parent", "--new-session", "--unshare-pid", "--clearenv",
           "--dir", "/home", "--setenv", "PATH", "/bin", "--ro-bind", "/lib", "/lib",
           "--ro-bind", "/lib64", "/lib64", "--ro-bind", shutil.which("node"), "/bin/node",
           "--ro-bind", str(ROOT), "/rt", "--dev", "/dev", "--proc", "/proc",
           "--tmpfs", "/tmp", "--seccomp", str(fd)]
    if (ROOT / "run.cjs").exists():
        cmd.extend(["--bind", str(Path.cwd()), "/rt/work", "--ro-bind", str(ROOT), "/rt/work/.wasm", "--chdir", "/",
                    "--", "/bin/node", "--stack-size=4000", "/rt/run.cjs", *args])
    else:
        cmd.extend(["--bind", str(Path.cwd()), "/src", "--ro-bind", str(ROOT), "/src/.wasm"])
        for path in (ROOT / "lib").iterdir():
            cmd.extend(["--ro-bind", str(path), "/src/" + path.name])
        cmd.extend(["--chdir", "/src", "--", "/bin/node", "/rt/run-lean.mjs", "/rt/lean.mjs",
                    "/src", "/src", "--", "-j1", *args])
    os.execvp("bwrap", cmd)


if __name__ == "__main__":
    if sys.argv[1:2] == ["prepare34"]:
        prepare34(Path(sys.argv[2]))
    elif sys.argv[1:2] == ["prepare33"]:
        prepare33(Path(sys.argv[2]))
    else:
        run(sys.argv[1:])
