"""Generate deterministic selected-row exits for the 26-edge rooted cuts.

The eight far graphs and 35 near-width orbits are checked by the imported Lean
atlas modules. Search results are only candidate witnesses until Lean replays
all generated `decide +kernel` declarations.
"""

from __future__ import annotations
import argparse
import hashlib
import subprocess
import shutil
import time
import psutil
import json
import re
from itertools import combinations
from pathlib import Path
from time import monotonic
from Order67FourFiveEighteenEdge49Far27Replay import pair_tables, adjacent
from Order67ResidualRootCertificates import ATLAS

WIDTHS = {
    5: [[4, 2, 2, 3, 3], [5, 2, 2, 2, 3], [6, 2, 2, 2, 2]],
    8: [
        [3, 3, 2, 2, 4],
        [3, 3, 2, 3, 3],
        [3, 4, 2, 2, 3],
        [3, 4, 2, 3, 2],
        [3, 4, 3, 2, 2],
        [3, 5, 2, 2, 2],
        [4, 4, 2, 2, 2],
    ],
    9: [
        [2, 2, 2, 2, 5],
        [2, 2, 2, 3, 4],
        [2, 2, 3, 3, 3],
        [2, 2, 3, 4, 2],
        [2, 3, 3, 2, 3],
    ],
    10: [
        [3, 3, 3, 3, 2],
        [3, 3, 3, 4, 1],
        [3, 3, 4, 2, 2],
        [3, 3, 4, 3, 1],
        [3, 3, 5, 2, 1],
        [3, 4, 4, 2, 1],
        [4, 3, 3, 3, 1],
        [4, 3, 4, 2, 1],
    ],
    11: [
        [3, 2, 2, 4, 2],
        [3, 2, 3, 3, 2],
        [3, 3, 2, 4, 1],
        [3, 3, 3, 3, 1],
        [4, 2, 2, 3, 2],
        [4, 3, 2, 3, 1],
        [5, 2, 2, 2, 2],
        [5, 3, 2, 2, 1],
    ],
    12: [[3, 3, 3, 3, 2], [3, 3, 3, 4, 1], [3, 3, 3, 5, 0], [3, 3, 4, 4, 0]],
}


def graphs():
    text = Path("Order67ResidualTwelveExactAtlasData.lean").read_text(encoding="utf8")
    rows = [
        tuple(map(int, re.findall(r"\d+", g)))
        for g in re.findall(r"#\[([^\[\]]+)\]", text)
    ]
    if len(rows) != 8 or any(len(r) != 12 for r in rows):
        raise ValueError("Expected eight exterior graphs")
    near = json.loads(ATLAS.read_bytes())["levels"][5]
    return rows, near


def independent_sets(rows, n, k):
    return [
        sum(1 << x for x in S)
        for S in combinations(range(n), k)
        if all(not adjacent(rows, a, b) for a, b in combinations(S, 2))
    ]


def choose(near, far, widths, common, touch, options):
    near_groups = [
        (G, independent_sets(far, 12, 5 - k))
        for k in (3, 4)
        for G in independent_sets(near, 5, k)
    ]

    def solve(rows, large):
        def dfs(remaining, assignment):
            if large:
                assigned = sum(1 << i for i in assignment)
                for g, far_groups in near_groups:
                    if g & assigned == g:
                        mask = 0
                        for i, v in assignment.items():
                            if g >> i & 1:
                                mask |= v
                        if any(not mask & h for h in far_groups):
                            return False
            if not remaining:
                return True
            i = min(remaining, key=lambda j: (len(remaining[j]), j))
            for x in remaining[i]:
                new = {}
                for j, dom in remaining.items():
                    if i == j:
                        continue
                    d = [
                        v
                        for v in dom
                        if (common[x & v] if adjacent(near, i, j) else touch[x | v])
                    ]
                    if not d:
                        break
                    new[j] = d
                else:
                    assignment[i] = x
                    if dfs(new, assignment):
                        return True
                    del assignment[i]
            return False

        return dfs({i: options[widths[i]] for i in rows}, {})

    for k in range(2, 6):
        for rows in combinations(range(5), k):
            if not solve(rows, False):
                return sorted(rows, key=lambda i: (len(options[widths[i]]), i)), False
    rows = list(range(5))
    if solve(rows, True):
        raise ValueError(f"unexcluded candidate near={near}, widths={widths}")
    return sorted(rows, key=lambda i: (len(options[widths[i]]), i)), True


def emit_modules(records, far_graphs, near_graphs, directory, bucket_size=64):
    """Emit deterministic Lean sources and their dependency-ordered manifest.

    The search results are untrusted until each generated source checks in Lean.
    For searches with four or five rows, checked buckets bound peak memory.
    """
    if len(records) != 280 or sum(bool(r["large"]) for r in records) != 23:
        raise ValueError("The complete 280-case / 23-large receipt is required")
    directory.mkdir(parents=True, exist_ok=True)
    manifest = []
    header = "namespace Erdos151.Order67\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n"
    for fi, far in enumerate(far_graphs):
        common, touching, options = pair_tables(far)
        bits = [
            sum(1 << m for group in options for m in group),
            sum(1 << m for m, valid in enumerate(common) if valid),
            sum(1 << m for m, valid in enumerate(touching) if valid),
        ]
        stem = f"Far26Table{fi:02d}"
        text = "import Order67FourFiveEighteenEdge49Far26CaseCheck\n" + header
        text += f"def f26Far{fi} : Array Nat := #{list(far)}\n"
        text += f"def f26Tables{fi} : RootedCutPackedTables := ⟨{', '.join(map(hex, bits))}⟩\n"
        text += f"theorem f26Tables{fi}_checked : rootedCutPackedTables 12 f26Far{fi} = f26Tables{fi} := by decide +kernel\n"
        text += f"def f26Options{fi} : Array (List Nat) := #{options}\n"
        text += f"theorem f26Options{fi}_checked : rootedCutPackedOptions f26Tables{fi} (rootedCutMaskOptions 12) = f26Options{fi} := by decide +kernel\n"
        text += "end Erdos151.Order67\n"
        (directory / f"{stem}.lean").write_text(text, encoding="utf8")
        manifest.append(stem)
    for fi in range(len(far_graphs)):
        data_module = f"Far26CaseData{fi:02d}"
        text = f"import Far26Table{fi:02d}\n" + header
        for ci, r in enumerate(records):
            if r["far"] != fi:
                continue
            text += (
                f"def f26Case{ci:03d} : EighteenEdge49Far26Case := "
                f"⟨f26Far{fi}, {r['near']}, {r['widths']}, {r['selected']}, {str(r['large']).lower()}⟩\n"
            )
        text += "end Erdos151.Order67\n"
        (directory / f"{data_module}.lean").write_text(text, encoding="utf8")
        manifest.append(data_module)
    groups = [[] for _ in far_graphs]
    for ci, r in enumerate(records):
        fi, ni = r["far"], r["near"]
        widths, selected, large = r["widths"], r["selected"], r["large"]
        near = near_graphs[ni]
        table, options, far = f"f26Tables{fi}", f"f26Options{fi}", f"f26Far{fi}"
        data = f"f26Case{ci:03d}"
        data_module = f"Far26CaseData{fi:02d}"
        accept = (
            f"rootedCutLargeIndependentCheck 5 12 #{near} {far}"
            if large
            else "(fun _ => true)"
        )
        pair = f"(rootedCutPackedPair #{near} {table})"
        search = f"residualRootSelectedRowsSearch {options} {widths} {selected} {pair} ({accept})"
        bucket_names = []
        if len(selected) >= 4:
            _, _, all_options = pair_tables(far_graphs[fi])
            domain = all_options[widths[selected[0]]]
            buckets = [
                domain[k : k + bucket_size] for k in range(0, len(domain), bucket_size)
            ]
            for bi, bucket in enumerate(buckets):
                module = f"Far26Case{ci:03d}Bucket{bi:03d}"
                name = f"f26Case{ci:03d}Bucket{bi:03d}"
                text = f"import {data_module}\n" + header
                text += f"theorem {name} : residualRootSelectedRowsBucket {options} {widths} {selected} {pair} ({accept}) {bucket} = false := by decide +kernel\n"
                text += "end Erdos151.Order67\n"
                (directory / f"{module}.lean").write_text(text, encoding="utf8")
                manifest.append(module)
                bucket_names.append((module, name, bucket))
        case_module = f"Far26Case{ci:03d}"
        imports = [data_module] if not bucket_names else [x[0] for x in bucket_names]
        text = "".join(f"import {name}\n" for name in imports) + header
        if bucket_names:
            buckets = [x[2] for x in bucket_names]
            expression = f"residualRootSelectedRowsBucket {options} {widths} {selected} {pair} ({accept})"
            text += f"private def buckets : List (List Nat) := {buckets}\n"
            text += f"private theorem allBuckets : buckets.all (fun b => !{expression} b) = true := by\n"
            text += f"  simp only [buckets, List.all_cons, List.all_nil, {', '.join(x[1] for x in bucket_names)}, Bool.not_false, Bool.true_and]\n"
            text += f"private theorem coverage : residualRootOptionsBucketCoverage {options} {widths} {selected} buckets = true := by decide +kernel\n"
            text += f"private theorem rejected : {search} = false := by\n"
            text += "  apply residual_root_selected_rows_excluded_by_buckets coverage\n  intro b hb\n  have h := List.all_eq_true.mp allBuckets b hb\n  simpa using h\n"
        text += f"theorem {data}_checked : eighteenEdge49Far26CaseCheck {data} = true := by\n"
        text += f"  have hNear : atlasLevel5Rows[{ni}]?.getD #[] = #{near} := by decide +kernel\n"
        text += f"  simp only [eighteenEdge49Far26CaseCheck, {data}, f26Tables{fi}_checked, eighteenEdge49Far26Options, f26Options{fi}_checked, hNear]\n"
        if bucket_names:
            text += (
                "  simp only [if_true]\n"
                if large
                else "  simp only [Bool.false_eq_true, ↓reduceIte]\n"
            )
            text += "  rw [rejected]\n"
        text += "  decide +kernel\nend Erdos151.Order67\n"
        (directory / f"{case_module}.lean").write_text(text, encoding="utf8")
        manifest.append(case_module)
        groups[fi].append((case_module, data))
    for fi, group in enumerate(groups):
        module = f"Far26Group{fi:02d}"
        text = "".join(f"import {m}\n" for m, _ in group) + header
        text += f"def f26Group{fi} : List EighteenEdge49Far26Case := [{', '.join(d for _, d in group)}]\n"
        text += f"theorem f26Group{fi}_checked : (f26Group{fi}).all eighteenEdge49Far26CaseCheck = true := by\n"
        text += f"  simp only [f26Group{fi}, List.all_cons, List.all_nil, {', '.join(d + '_checked' for _, d in group)}, Bool.true_and]\nend Erdos151.Order67\n"
        (directory / f"{module}.lean").write_text(text, encoding="utf8")
        manifest.append(module)
    module = "Far26Cases"
    text = "".join(f"import Far26Group{i:02d}\n" for i in range(len(groups))) + header
    text += (
        "def f26Cases : List EighteenEdge49Far26Case := "
        + " ++ ".join(f"f26Group{i}" for i in range(len(groups)))
        + "\n"
    )
    text += "theorem f26Cases_checked : f26Cases.all eighteenEdge49Far26CaseCheck = true := by\n"
    text += (
        "  simp only [f26Cases, List.all_append, "
        + ", ".join(f"f26Group{i}_checked" for i in range(len(groups)))
        + ", Bool.true_and]\nend Erdos151.Order67\n"
    )
    (directory / f"{module}.lean").write_text(text, encoding="utf8")
    manifest.append(module)
    (directory / "manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf8"
    )
    return len(manifest)


def emit_lookup_module(directory):
    """Emit the small finite lookup from the checked case groups to the physical callback."""
    lines = [
        *(f"import Far26Group{i:02d}" for i in range(8)),
        "import Order67FourFiveEighteenEdge49Far26Physical",
        "namespace Erdos151.Order67",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
    ]
    lines += [
        "private def f26GroupCoverage (cases : List EighteenEdge49Far26Case) : Bool :=",
        "  (List.finRange 14).all fun i => (eighteenEdge49Far26Representatives i.val).all fun widths =>",
        "    cases.any fun c => decide (c.nearIndex = i.val ∧ c.widths = widths)",
        "private def f26GroupUniform (cases : List EighteenEdge49Far26Case) (far : Array Nat) : Bool :=",
        "  cases.all fun c => decide (c.far = far)",
        "private theorem f26GroupLookup (cases : List EighteenEdge49Far26Case) (far : Array Nat)",
        "    (hAll : cases.all eighteenEdge49Far26CaseCheck = true)",
        "    (hUniform : f26GroupUniform cases far = true) (hCover : f26GroupCoverage cases = true)",
        "    (i : Fin 14) (widths : List Nat) (hw : widths ∈ eighteenEdge49Far26Representatives i.val) :",
        "    ∃ selected large, eighteenEdge49Far26CaseCheck ⟨far, i.val, widths, selected, large⟩ = true := by",
        "  have hI := List.all_eq_true.mp hCover i (List.mem_finRange i)",
        "  have hW := List.all_eq_true.mp hI widths hw",
        "  obtain ⟨c, hc, hm⟩ := List.any_eq_true.mp hW",
        "  have hMatch : c.nearIndex = i.val ∧ c.widths = widths := of_decide_eq_true hm",
        "  have hFar : c.far = far := of_decide_eq_true (List.all_eq_true.mp hUniform c hc)",
        "  have hCase := List.all_eq_true.mp hAll c hc",
        "  cases c with",
        "  | mk f j w selected large =>",
        "    simp only at hMatch hFar hCase",
        "    rcases hMatch with ⟨rfl, rfl⟩",
        "    subst f",
        "    exact ⟨selected, large, hCase⟩",
        "",
    ]
    for fi in range(8):
        lines += [
            f"private theorem f26Group{fi}_lookup : f26GroupCoverage f26Group{fi} = true := by decide +kernel",
            f"private theorem f26Group{fi}_uniform : f26GroupUniform f26Group{fi} f26Far{fi} = true := by decide +kernel",
        ]
    lines += [
        "",
        "theorem eighteen_edge49_far26_cases_covered : EighteenEdge49Far26CasesCovered := by",
        "  intro i far widths hFar hWidths",
        "  simp only [residualTwelveExactAtlasRows, List.mem_cons, List.not_mem_nil, or_false] at hFar",
        "  rcases hFar with h | h | h | h | h | h | h | h",
    ]
    for fi in range(8):
        lines += [
            f"  · have hf : far = f26Far{fi} := h",
            "    subst far",
            f"    exact f26GroupLookup f26Group{fi} f26Far{fi} f26Group{fi}_checked f26Group{fi}_uniform f26Group{fi}_lookup i widths hWidths",
        ]
    lines += ["", "end Erdos151.Order67", ""]
    module = directory / "Far26Coverage.lean"
    module.write_text("\n".join(lines), encoding="utf8")
    return module


def split_groups(source, destination, records_path):
    """Create eight independently resumable, non-overlapping exterior builds.

    Seed only source-identical modules already recorded as successfully checked.
    The destination must not exist, so no prior results are overwritten.
    """
    if destination.exists():
        raise ValueError(f"Split destination already exists: {destination}")
    records = json.loads(records_path.read_text(encoding="utf8"))
    if len(records) != 280:
        raise ValueError("Expected all 280 records")
    original = json.loads((source / "manifest.json").read_text(encoding="utf8"))
    receipt = json.loads((source / "build-receipt.json").read_text(encoding="utf8"))
    digest = hashlib.sha256((source / "manifest.json").read_bytes())
    for name in original:
        digest.update(name.encode("utf8"))
        digest.update((source / f"{name}.lean").read_bytes())
    if digest.hexdigest() != receipt["source_sha256"]:
        raise ValueError("Original source fingerprint does not match its receipt")
    old_checked = set(receipt["checked"])
    destination.mkdir(parents=True)
    for fi in range(8):
        group = destination / f"group{fi:02d}"
        group.mkdir()
        indices = {i for i, r in enumerate(records) if r["far"] == fi}
        wanted = {
            f"Far26Table{fi:02d}",
            f"Far26CaseData{fi:02d}",
            f"Far26Group{fi:02d}",
        }
        for name in original:
            match = re.fullmatch(r"Far26Case(\d{3})(?:Bucket\d{3})?", name)
            if match and int(match.group(1)) in indices:
                wanted.add(name)
        manifest = [name for name in original if name in wanted]
        if len(indices) != 35 or f"Far26Group{fi:02d}" not in manifest:
            raise ValueError(f"Incomplete group {fi}")
        checked = []
        for name in manifest:
            shutil.copy2(source / f"{name}.lean", group / f"{name}.lean")
            obj = source / f"{name}.olean"
            if name in old_checked and obj.exists():
                shutil.copy2(obj, group / f"{name}.olean")
                checked.append(name)
        (group / "manifest.json").write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf8"
        )
        h = hashlib.sha256((group / "manifest.json").read_bytes())
        for name in manifest:
            h.update(name.encode("utf8"))
            h.update((group / f"{name}.lean").read_bytes())
        (group / "build-receipt.json").write_text(
            json.dumps({"source_sha256": h.hexdigest(), "checked": checked}, indent=2)
            + "\n",
            encoding="utf8",
        )
        print(f"GROUP {fi} modules={len(manifest)} seeded={len(checked)}", flush=True)


def checked_receipt(directory):
    """Verify a build receipt against its complete frozen source manifest."""
    manifest_path = directory / "manifest.json"
    modules = json.loads(manifest_path.read_text(encoding="utf8"))
    receipt = json.loads((directory / "build-receipt.json").read_text(encoding="utf8"))
    digest = hashlib.sha256(manifest_path.read_bytes())
    for name in modules:
        digest.update(name.encode("utf8"))
        digest.update((directory / f"{name}.lean").read_bytes())
    if digest.hexdigest() != receipt["source_sha256"]:
        raise ValueError(f"Source fingerprint mismatch: {directory}")
    return modules, receipt


def sync_group(source, destination):
    """Seed a stopped group build from already checked, byte-identical modules."""
    source_modules, source_receipt = checked_receipt(source)
    target_modules, target_receipt = checked_receipt(destination)
    source_checked = set(source_receipt["checked"])
    target_checked = set(target_receipt["checked"])
    copied = 0
    for name in target_modules:
        if name in target_checked or name not in source_checked:
            continue
        if name not in source_modules:
            raise ValueError(f"Source manifest lacks {name}")
        if (source / f"{name}.lean").read_bytes() != (
            destination / f"{name}.lean"
        ).read_bytes():
            raise ValueError(f"Source differs for {name}")
        obj, target_obj = source / f"{name}.olean", destination / f"{name}.olean"
        if not obj.exists():
            raise ValueError(f"Missing checked olean {obj}")
        if target_obj.exists() and obj.read_bytes() != target_obj.read_bytes():
            raise ValueError(f"Existing unrecorded olean differs: {target_obj}")
        if not target_obj.exists():
            shutil.copy2(obj, target_obj)
        target_receipt["checked"].append(name)
        copied += 1
    temporary = (destination / "build-receipt.json").with_suffix(".tmp")
    temporary.write_text(json.dumps(target_receipt, indent=2) + "\n", encoding="utf8")
    temporary.replace(destination / "build-receipt.json")
    print(f"SYNCED {copied} checked modules into {destination}", flush=True)


def merge_groups(groups_directory, destination):
    """Merge eight completed, source-identical group builds into an idle build.

    Stop the destination runner first: it owns its in-memory receipt while active.
    A checked group is accepted only when its entire manifest is in its receipt.
    """
    modules, receipt = checked_receipt(destination)
    allowed = set(modules)
    checked = set(receipt["checked"])
    merged = 0
    for fi in range(8):
        group = groups_directory / f"group{fi:02d}"
        group_modules, group_receipt = checked_receipt(group)
        if not set(group_modules).issubset(set(group_receipt["checked"])):
            raise ValueError(f"Group is not completely checked: {group}")
        for name in group_modules:
            if name not in allowed:
                raise ValueError(f"Unexpected group module {name}")
            source, target = group / f"{name}.lean", destination / f"{name}.lean"
            if source.read_bytes() != target.read_bytes():
                raise ValueError(f"Source differs for {name}")
            obj, target_obj = group / f"{name}.olean", destination / f"{name}.olean"
            if not obj.exists():
                raise ValueError(f"Missing checked olean {obj}")
            if name in checked and target_obj.exists():
                continue
            if target_obj.exists() and target_obj.read_bytes() != obj.read_bytes():
                raise ValueError(f"Existing unrecorded olean differs: {target_obj}")
            if not target_obj.exists():
                shutil.copy2(obj, target_obj)
            checked.add(name)
            receipt["checked"].append(name)
            merged += 1
    temporary = (destination / "build-receipt.json").with_suffix(".tmp")
    temporary.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
    temporary.replace(destination / "build-receipt.json")
    print(f"MERGED {merged} checked modules into {destination}", flush=True)


def build_modules(directory, core):
    """Replay one module at a time on core 5, pausing during low system memory.

    The frozen manifest and all source bytes are hashed. A changed source set
    requires a fresh output directory; successful modules survive interruptions.
    LEAN_PATH must include the output directory and checked dependencies.
    """
    manifest_path = directory / "manifest.json"
    modules = json.loads(manifest_path.read_text(encoding="utf8"))
    digest = hashlib.sha256(manifest_path.read_bytes())
    for name in modules:
        digest.update(name.encode("utf8"))
        digest.update((directory / f"{name}.lean").read_bytes())
    fingerprint = digest.hexdigest()
    receipt_path = directory / "build-receipt.json"
    if receipt_path.exists():
        receipt = json.loads(receipt_path.read_text(encoding="utf8"))
        if receipt["source_sha256"] != fingerprint:
            raise ValueError("Source or manifest changed; use a fresh build directory")
    else:
        receipt = {"source_sha256": fingerprint, "checked": []}
    checked = set(receipt["checked"])
    runner = psutil.Process()
    runner.cpu_affinity([core])
    runner.nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
    lean = Path("open-math-agents/.oma/toolchain/bin/lean.exe")
    gib = 1 << 30
    for index, module in enumerate(modules):
        source, target = directory / f"{module}.lean", directory / f"{module}.olean"
        if module in checked and target.exists():
            continue
        print(f"CHECK {index + 1}/{len(modules)} {module}", flush=True)
        start = time.monotonic()
        peak = 0
        paused = False
        low_since = None
        process = subprocess.Popen(
            [str(lean), "-j1", "-M4000", "-o", str(target), str(source)],
            creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS,
        )
        child = psutil.Process(process.pid)
        try:
            while process.poll() is None:
                now = time.monotonic()
                try:
                    rss = child.memory_info().rss
                except psutil.NoSuchProcess:
                    break
                peak = max(peak, rss)
                available = psutil.virtual_memory().available
                if rss > 4.75 * gib:
                    if paused:
                        child.resume()
                        paused = False
                    child.terminate()
                    print("STOP working-set limit", flush=True)
                    break
                if paused:
                    if available >= 5 * gib:
                        child.resume()
                        paused = False
                        low_since = None
                        print("RESUME memory recovered", flush=True)
                elif available < 4 * gib:
                    if low_since is None:
                        low_since = now
                    elif now - low_since >= 8:
                        child.suspend()
                        paused = True
                        print("PAUSE low system memory", flush=True)
                else:
                    low_since = None
                time.sleep(0.8)
        except BaseException:
            if paused:
                child.resume()
            child.terminate()
            process.wait()
            raise
        status = process.wait()
        print(
            f"RESULT {module} status={status} seconds={time.monotonic() - start:.1f} peakMiB={peak // (1 << 20)}",
            flush=True,
        )
        if status:
            raise SystemExit(status)
        checked.add(module)
        receipt["checked"].append(module)
        temporary = receipt_path.with_suffix(".tmp")
        temporary.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
        temporary.replace(receipt_path)
    print(f"CHECKED {len(checked)} modules; source_sha256={fingerprint}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--first-large", action="store_true")
    parser.add_argument("--emit-dir", type=Path)
    parser.add_argument("--bucket-size", type=int, default=64)
    parser.add_argument("--build-dir", type=Path)
    parser.add_argument("--core", type=int, default=5)
    parser.add_argument("--sync-from", type=Path)
    parser.add_argument("--sync-group", type=Path)
    parser.add_argument("--merge-groups", type=Path)
    parser.add_argument("--merge-dir", type=Path)
    parser.add_argument("--split-source", type=Path)
    parser.add_argument("--split-dir", type=Path)
    parser.add_argument("--records", type=Path)
    parser.add_argument("--emit-lookup", type=Path)
    args = parser.parse_args()
    if args.sync_from:
        if args.sync_group is None:
            parser.error("--sync-from requires --sync-group")
        sync_group(args.sync_from, args.sync_group)
        return
    if args.merge_groups:
        if args.merge_dir is None:
            parser.error("--merge-groups requires --merge-dir")
        merge_groups(args.merge_groups, args.merge_dir)
        return
    if args.split_source:
        if args.split_dir is None or args.records is None:
            parser.error("--split-source requires --split-dir and --records")
        split_groups(args.split_source, args.split_dir, args.records)
        return
    if args.emit_lookup:
        print(emit_lookup_module(args.emit_lookup))
        return
    if args.build_dir:
        build_modules(args.build_dir, args.core)
        return
    far_graphs, near_graphs = graphs()
    records = []
    for fi, far in enumerate(far_graphs):
        common, touch, options = pair_tables(far)
        for ni, width_lists in WIDTHS.items():
            near = tuple(near_graphs[ni])
            for widths in width_lists:
                if args.pilot and (fi, ni, tuple(widths)) not in {
                    (0, 5, (6, 2, 2, 2, 2)),
                    (0, 9, (2, 2, 2, 2, 5)),
                    (7, 12, (3, 3, 4, 4, 0)),
                }:
                    continue
                start = monotonic()
                selected, large = choose(near, far, widths, common, touch, options)
                record = {
                    "far": fi,
                    "near": ni,
                    "widths": widths,
                    "selected": selected,
                    "large": large,
                }
                records.append(record)
                print(record, "sec", round(monotonic() - start, 2), flush=True)
                if args.first_large and large:
                    if args.json:
                        args.json.write_text(
                            json.dumps(records, indent=2) + "\n", encoding="utf8"
                        )
                    return
    if args.json:
        args.json.write_text(json.dumps(records, indent=2) + "\n", encoding="utf8")
    print("cases", len(records), "large", sum(r["large"] for r in records), flush=True)
    if args.emit_dir:
        print(
            "emitted modules",
            emit_modules(
                records, far_graphs, near_graphs, args.emit_dir, args.bucket_size
            ),
            flush=True,
        )


if __name__ == "__main__":
    main()
