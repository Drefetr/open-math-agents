# Zero-mark degree-six incidence certificates

The archive covers order 67 with fourteen highs, ordinary independence twelve, zero eight-spoke highs, maximum bare degree ten, maximum bare high degree six, and no `(10,6)` or `(10,7)`. All 107 outside groups match their Burnside counts. The census covers 236,963,732 rooted graphs and finds 140 rooted labels, representing 112 distinct typed configurations. Terminal-pair compatibility excludes 88, empty compulsory low pools exclude 14, and empty terminal menus exclude five. Lean checks refutations for the five remaining incidence formulas. [Census receipt](h6-census.jsonl) · [Case manifest](manifest.json)

From the repository root, check the full label fingerprint, regenerate the incidence blueprints, and verify the clause selections and artifact hashes.

```sh
python -B Order67FourteenHighMaxTenZeroMarkNoDIncidence.py --degree 6 --complete \
  --manifest order67_zero_mark_no_d_replay/manifest.json \
  order67_zero_mark_no_d_replay/h6-census.jsonl
```

With the built repository dependencies on `LEAN_PATH`, check the numbered formula and binary LRAT trace.

```sh
for blueprint in order67_zero_mark_no_d_replay/case-*.json; do
  case_path="${blueprint%.json}"
  lean -j1 --run Order67SequentialReplay.lean \
    "$blueprint" "$case_path.cnf" "$case_path.lrat" || exit
done
```

To regenerate the full formulas, substitute `--emit-formulas replays-full` for `--manifest order67_zero_mark_no_d_replay/manifest.json`. For cases marked as reduced in the manifest, run `python -B -m order67_zero_mark_no_d_replay.reduce replays-full/CASE.json replays-reduced` with the pinned PySAT version. CaDiCaL 2.1.2 generated each binary trace from its archived formula with `cadical -q --lrat CASE.cnf CASE.lrat`.

The [rooted census generator](../Order67FourteenHighMaxTenZeroMarkNoD.py) uses the compiled adjacent Rust scanner. Run it with `--degree 6` and `--native PATH` to reproduce the group counts and labels. Kernel verification of the full rooted enumeration and of every graph-to-incidence step remains open. The [ambient graph proof](../Order67ZeroMarkAllWidthSixXI.lean) for the all-width-six XI subcase is listed separately in the manifest.

Lean now rules out each of the five archived labels directly as an ambient graph. A zero-excess receiving terminal makes compulsory shared lows distinct. The source terminal must spend a discard slot or retained-contact excess for each. In the all-grade-nine cycle case, the two short path terminals would conflict through their actual discard pairs. A full path terminal then excludes all three ranks of a cycle center on its selected side. [Two path cases](../Order67ZeroMarkDegreeSixArchivePath.lean) · [Middle case](../Order67ZeroMarkDegreeSixArchiveMiddle.lean) · [Cycle with a grade-eight high](../Order67ZeroMarkDegreeSixArchiveCycle.lean) · [All-grade-nine cycle](../Order67ZeroMarkDegreeSixArchiveAllCycle.lean)
