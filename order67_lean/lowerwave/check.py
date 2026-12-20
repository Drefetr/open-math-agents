"""Build the lower-bound consumers from source with the pinned Lean compiler."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "order67_lean/lowerprices"))
import check as price


def run(work):
    version = subprocess.check_output([price.LEAN, "--version"], text=True)
    assert price.PIN in version and "version 4.33.1," in version
    print(version, flush=True)
    # Use the same input audit and extraction as the individual price build.
    price.run(work, argparse.Namespace(inputs_only=True))
    src = work / "generated"
    price.TARGET = "order67_lean.lowerwave.WaveCheck"
    files = dict(price.graph(src))
    obj = work / "objects"
    env = dict(os.environ, LEAN_PATH=str(obj))
    deps = {p: {Path(m.replace(".", "/") + ".lean")
                for m in re.findall(r"^import\s+(order67_lean\.[\w.]+)", f.read_text(), re.M)}
            for p, f in files.items()}

    def build(p):
        out = obj / p.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            [price.LEAN, "-j1", "-s65536", "-DwarningAsError=true", "-DElab.async=false",
             "-o", out, p], env=env, cwd=src if files[p].is_relative_to(src) else root,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout, flush=True)
            result.check_returncode()
        if p == price.OWN / "Consumer.lean":
            price.audit(result.stdout)
        reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
                             result.stdout, re.M)
        assert len(reports) == len(re.findall(r"^#print axioms ", files[p].read_text(), re.M)), p
        for name, names in reports:
            assert set(names.replace(",", " ").split()) <= price.ALLOWED, name
        return len(reports)

    jobs = max(1, int(os.environ.get("JOBS", "2")))
    running, done, total = {}, set(), 0
    with ThreadPoolExecutor(jobs) as pool:
        while deps or running:
            for p in list(deps):
                if len(running) >= jobs:
                    break
                if deps[p] <= done:
                    running[pool.submit(build, p)] = p
                    del deps[p]
            assert running, deps
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                total += task.result()
                p = running.pop(task)
                done.add(p)
                print(len(done), p, flush=True)
    print(len(done), "modules and", total, "axiom reports checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
