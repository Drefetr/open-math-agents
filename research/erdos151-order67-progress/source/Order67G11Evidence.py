"""Collect or inspect the audit evidence for one frozen G11 proof revision.

Use --build on the output directory of Order67G11Rebuild.py to collect a
new archive. With no --build, read an existing archive and check all source
and log hashes against its Git tree. Pass --replay to rerun the frozen
Python checks, which need only the standard library. Supply --sha256 from
an independent source to check the archive before opening it.
"""
import argparse
import gzip
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

from Order67G11Rebuild import ROOT, digest, git, snapshot

DRIVER = "Order67G11Audit"
STAGES = "Order67Generalisation12ConditionalAudit"
STAGE_REPLAYS = ["Verify", "TriangleLift", "TwentyTables", "Stages"]
STAGE_TYPES = {
    "two_stage": (" (ceiling : Generalisation12.Luna.Ceiling 11 52)"
                  " (rows11 : Generalisation12.Luna.WeightedRows G12.rawStage60 48 52)"
                  " (rows12 : Generalisation12.Luna.WeightedRows G12.rawStage67 55 59)"),
    "via_two_stage": "",
    "wide": " (floors : Generalisation12.Luna.ReducedRows G12.wideStage67 55 60)",
    "via_wide": "",
}
WORDS = ["thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
         "nineteen", "twenty", "twenty_one", "twenty_two", "twenty_three", "twenty_four",
         "twenty_five"]
REPLAYS = ["Render", "Verify", "SixteenCeiling", "SeventeenTables", "SeventeenCeiling",
           "SeventeenVerify", "EighteenTables", "EighteenColour", "EighteenVerify",
           "TriangleLift", "TriangleSeven", "NineteenTables", "NineteenColour", "NineteenVerify",
           "CoreSize", "CoreSizeEight", "CoreSizeNine", "TwentyTables", "RemovalCheck",
           "TwentyColour", "TwentyVerify", "TwentyOneColour", "TwentyOneTables",
           "PoolCheck", "TwentyOneVerify", "CoreSizeTen", "TwentyTwoColour", "CoreExcess",
           "TwentyTwoTables", "DynamicCheck", "TwentyTwoVerify", "Stages",
           "CoreDiamond", "CoreEight", "TwentyThreeColour", "TwentyThreeTables",
           "TwentyThreeVerify", "FlowCheck", "FlowRender"]
TWENTY_FOUR_REPLAYS = ["ZeroAtlas", "ZeroPrices", "TwentyFourColour",
                       "TwentyFourVerify", "TideCheck", "TideRender"]
TWENTY_FIVE_REPLAYS = ["PairVerify", "TenRootFinite", "ElevenRootFinite", "ElevenRootFiniteFive",
                       "SurgeCheck", "SurgeRender", "TwentyFiveVerify", "TwentyFiveColour"]
FRONTIER_TYPES = {
    "twenty_six_high_one_heavy": (26, "(he : (G11.Band.heavySet G).card ≤ 1)"),
    "twenty_nine_high_width": (29, "(hw : ∀ (v : Fin 67), G.degree v + bareDegree G v ≤ 21)"),
    "twenty_nine_high_local": (29, "(hl : ∀ (v : Fin 67), ∀ I ⊆ G.neighborFinset v, G.IsIndepSet ↑I → I.card ≤ 10)"),
    "twenty_nine_high_indepNum_ten": (29, "(ha : G.indepNum ≤ 10)"),
}
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def identify(manifest, audit):
    """Match the exact printed types, including every premise, and the counts."""
    inventory = re.findall(r"^MODULE (\S+) (\d+)$", audit, flags=re.M)
    modules = manifest["modules"]
    names = {m for m, _ in inventory}
    require(len(names) == len(inventory) and names == set(modules) - {manifest["target"]},
            "Mismatch between the transitive audit and the compiled source inventory")
    total = f"VERIFIED {len(inventory)} modules and {sum(int(c) for _, c in inventory)} constants"
    require(manifest.get("audit") == total and total in audit.splitlines(), "Incorrect audit count")
    flat = " ".join(audit.split())
    types = []

    def verify_type(name, expected):
        printed = re.search(r"^" + re.escape(name) + r" [^\n]*(?:\n [^\n]*)*", audit, flags=re.M)
        require(printed and " ".join(printed.group().split()) == expected, f"Changed signature for {name}")
        report = f"'{name}' depends on axioms: [" + ", ".join(ALLOWED) + "]"
        require(report in flat, f"Unexpected axiom report for {name}")
        types.append(expected)

    for k, word in enumerate(WORDS, 13):
        for title, result in (("safe_fourteen", "∃ T, 14 ≤ T.card ∧ Safe G T"),
                              ("transversal", "G.cliqueTransversalNumber ≤ 53")):
            name = f"Erdos151.Order67.{title}_of_at_most_{word}_high"
            expected = (name + " {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) "
                        f"(hc : highCount G ≤ {k}) : {result}")
            owner = "Order67G11" + "".join(p.title() for p in word.split("_"))
            if k > 14 and owner not in modules:
                require(name not in flat, f"Unexpected endpoint outside {owner}")
                continue
            verify_type(name, expected)
    if manifest["target"] == STAGES or "Order67G11TwoStage" in modules:
        graph = " {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) : "
        for word, premises in STAGE_TYPES.items():
            for title, result in (("safe_fourteen", "∃ T, 14 ≤ T.card ∧ Safe G T"),
                                  ("transversal", "G.cliqueTransversalNumber ≤ 53")):
                name = f"Erdos151.Order67.{title}_thirteen_high_{word}"
                expected = name + premises + graph + result
                verify_type(name, expected)
    frontier = {}
    if "Order67G11Frontier" in modules:
        frontier.update(FRONTIER_TYPES)
    if "Order67G11Double" in modules:
        frontier["twenty_six_high_two_heavy"] = (26, "(he : (G11.Band.heavySet G).card ≤ 2)")
    if "Order67G11Triple" in modules:
        frontier["twenty_six_high_three_heavy"] = (26, "(he : (G11.Band.heavySet G).card ≤ 3)")
    if frontier:
        for tag, (k, premise) in frontier.items():
            graph = " {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) " + f"(hc : highCount G ≤ {k}) "
            for title, result in (("safe_fourteen", "∃ T, 14 ≤ T.card ∧ Safe G T"),
                                  ("transversal", "G.cliqueTransversalNumber ≤ 53")):
                name = f"Erdos151.Order67.{title}_of_at_most_{tag}"
                verify_type(name, f"{name}{graph}{premise} : {result}")
    return types


def frozen_inputs(revision):
    paths = git("ls-tree", "--name-only", revision).decode("utf-8").splitlines()
    return {p: git("show", f"{revision}:{p}") for p in paths
            if re.fullmatch(r"Order67G11\w*\.(?:py|json)", p)}


def replay_list(sources):
    if STAGES in sources:
        return STAGE_REPLAYS
    if "Order67G11Frontier" in sources:
        checks = REPLAYS + TWENTY_FOUR_REPLAYS + TWENTY_FIVE_REPLAYS + ["FrontierVerify"]
        if "Order67G11Double" in sources:
            checks.append("DoubleVerify")
        if "Order67G11Triple" in sources:
            checks.append("TripleVerify")
        return checks
    if "Order67G11TwentyFive" in sources:
        return REPLAYS + TWENTY_FOUR_REPLAYS + TWENTY_FIVE_REPLAYS
    if "Order67G11TwentyFour" in sources:
        return REPLAYS + TWENTY_FOUR_REPLAYS
    return REPLAYS


def replays(inputs, sources):
    """Run the pinned replay code and tables without any working-tree imports."""
    if "Order67G11TwentyFive" in sources:
        require(all(f"Order67G11{tag}.py" in inputs for tag in replay_list(sources)),
                "Missing a required numerical replay for this high-count bound")
    logs = {}
    env = dict(os.environ, PYTHONUTF8="1", PYTHONPATH="", PYTHONNOUSERSITE="1",
               PYTHONOPTIMIZE="")
    with tempfile.TemporaryDirectory(prefix="g11-replay-") as tmp:
        root = Path(tmp)
        for name, data in inputs.items():
            (root / name).write_bytes(data)
        for path, data in sources.values():
            if len(path.parts) == 1:
                (root / path).write_bytes(data)
        for tag in replay_list(sources):
            name = f"Order67G11{tag}.py"
            if name not in inputs:
                continue
            additional = ["--check"] if tag == "Render" and b"--check" in inputs[name] else []
            if tag == "Verify" and STAGES in sources:
                additional = ["Order67G11Certificate.json"]
            args = ["-B", name, *additional]
            print("python", *args, flush=True)
            proc = subprocess.run([sys.executable, *args], env=env, cwd=tmp,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(proc.stdout.decode("utf-8", errors="replace"))
            # The initial fourteen-high renderer writes the module in this temporary directory.
            if tag == "Render":
                for path, data in sources.values():
                    if len(path.parts) == 1:
                        require(data == (root / path).read_bytes(), f"Regeneration mismatch in {path}")
            output = proc.stdout.replace(b"\r\n", b"\n")
            logs["replays/" + tag + ".log"] = ("python " + " ".join(args) + "\n").encode() + output
    return logs


def closure(manifest, reductions):
    rev = manifest["revision"]
    require(re.fullmatch(r"[0-9a-f]{40}", rev), "Expected a full commit hash")
    require(manifest["target"] in (DRIVER, STAGES), "Expected an approved audit target")
    sources, deps = snapshot(rev, reductions, manifest["target"])
    require(set(sources) == set(manifest["modules"]), "Source set differs from the pinned tree")
    # Recompute the input closure keys recursively in build order.
    version = {k: manifest[k] for k in ("version", "formal_revision", "official_problem_sha256",
                                       "mathlib_sha256", "options")}
    key = digest(json.dumps(version, sort_keys=True).encode())
    verified = {}
    for name, (path, data) in sources.items():
        ent = manifest["modules"][name]
        require(ent["returncode"] == 0 and re.fullmatch(r"[0-9a-f]{64}", ent.get("object", "")),
                f"Build did not succeed on {name}")
        require(ent["source"] == digest(data) and ent["imports"] == deps[name], f"Source mismatch at {path}")
        verified[name] = digest((key + name + digest(data) +
                                 "".join(verified[d] for d in deps[name])).encode())
        require(verified[name] == ent["key"], f"Dependency key mismatch at {name}")
    return sources


def inspect(manifest, files):
    for name, ent in manifest["modules"].items():
        log = files[f"logs/{name}.log"]
        require(digest(log) == ent["log"], f"Log mismatch at {name}")
        require(b"sorryAx" not in log and b"error:" not in log, f"Invalid log for {name}")
    return identify(manifest, files[f"logs/{manifest['target']}.log"].decode("utf-8-sig").replace("\r", ""))


def collect(build, out):
    files = {"manifest.json": (build / "manifest.json").read_bytes()}
    m = json.loads(files["manifest.json"])
    sources = closure(m, build / "src")
    for name, (path, data) in sources.items():
        require(digest((build / "obj" / path.with_suffix(".olean")).read_bytes()) ==
                m["modules"][name]["object"], f"Object changed after compilation of {name}")
        require(data == (build / "src" / path).read_bytes(), f"Unexpected build source at {path}")
        log = "logs/" + name + ".log"
        files[log] = (build / log).read_bytes()
        if name.startswith("OMAReductions."):
            files[path.as_posix()] = data
    types = inspect(m, files)
    inputs = frozen_inputs(m["revision"])
    files.update(replays(inputs, sources))
    info = {
        "revision": m["revision"], "audit": m["audit"], "allowed_axioms": ALLOWED,
        "endpoint_types": types,
        "inputs": {name: digest(data) for name, data in inputs.items()},
        "python": sys.version,
        "rebuild": (f'python -B Order67G11Rebuild.py --revision {m["revision"]} '
                    f'--target {m["target"]} --out .local/g11-release --reductions <archive_directory>'),
        "lean_invocation": "lean -j1 -s65536 --root=<src> -o <obj>/<module>.olean <src>/<module>.lean",
        "search_path": ["<obj>", "<formal>/.lake/build/lib/lean",
                        "<formal>/.lake/packages/*/.lake/build/lib/lean"],
        "project_objects": "Fresh project closure with hash-checked continuation on identical dependencies",
        "prebuilt_inputs": "Lean and the installed formal-conjectures and Lake libraries",
        "hashes": {k: digest(v) for k, v in sorted(files.items())},
    }
    files["evidence.json"] = (json.dumps(info, indent=2, ensure_ascii=False) + "\n").encode()
    with out.open("wb") as stream, gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w:") as tar:
            for name, data in sorted(files.items()):
                item = tarfile.TarInfo(name)
                item.size = len(data)
                tar.addfile(item, io.BytesIO(data))


def check(archive, replay, expected_sha256=None):
    content = archive.read_bytes()
    archive_sha256 = digest(content)
    if expected_sha256 is not None:
        require(archive_sha256 == expected_sha256.lower(), "Archive does not match expected SHA-256")
    with tarfile.open(fileobj=io.BytesIO(content), mode="r:gz") as tar:
        files = {}
        for item in tar:
            require(item.isfile() and item.name not in files, f"Unexpected member {item.name}")
            files[item.name] = tar.extractfile(item).read()
    info = json.loads(files.pop("evidence.json"))
    require(info["hashes"] == {k: digest(v) for k, v in files.items()}, "Archive hash mismatch")
    m = json.loads(files["manifest.json"])
    require(info["revision"] == m["revision"] and info["audit"] == m["audit"], "Wrong revision or count")
    require(info["allowed_axioms"] == ALLOWED, "Changed axiom list")
    require(inspect(m, files) == info["endpoint_types"], "Endpoint summary differs from Lean output")
    with tempfile.TemporaryDirectory(prefix="g11-reductions-") as tmp:
        root = Path(tmp)
        (root / "OMAReductions").mkdir()
        for name, data in files.items():
            if re.fullmatch(r"OMAReductions/\w+\.lean", name):
                (root / name).write_bytes(data)
        sources = closure(m, root)
    inputs = frozen_inputs(m["revision"])
    require(info["inputs"] == {k: digest(v) for k, v in inputs.items()}, "Replay input mismatch")
    expected = {f"replays/{s}.log" for s in replay_list(sources) if f"Order67G11{s}.py" in inputs}
    logs = {k: v for k, v in files.items() if k.startswith("replays/")}
    require(set(logs) == expected, "Missing replay output")
    if replay:
        require(replays(inputs, sources) == logs, "Arithmetic replay changed")
    print(m["revision"], m["audit"])
    print(len(info["endpoint_types"]), "endpoint signatures,", len(logs), "arithmetic logs")
    print("Manifest SHA256", digest(files["manifest.json"]))
    print("Audit SHA256", digest(files[f"logs/{m['target']}.log"]))
    print("Archive SHA256", archive_sha256)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="Collect evidence from this completed build directory")
    parser.add_argument("--archive", type=Path, default=ROOT / "Order67G11Verification.tar.gz")
    parser.add_argument("--replay", action="store_true", help="Repeat the arithmetic in the archived revision")
    parser.add_argument("--sha256", help="Require a matching SHA-256 before reading an existing archive")
    opts = parser.parse_args()
    if opts.sha256 is not None:
        if opts.build or not re.fullmatch(r"[A-Fa-f0-9]{64}", opts.sha256):
            parser.error("--sha256 expects a 64-digit hex digest and cannot be combined with --build")
    if opts.build:
        collect(opts.build, opts.archive)
    check(opts.archive, opts.replay, opts.sha256)


if __name__ == "__main__":
    main()
