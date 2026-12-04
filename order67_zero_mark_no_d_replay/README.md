# Zero-mark degree-six incidence certificates

The case manifest covers the first typed configuration left by the terminal-pair and actual-low mask screens at order 67, with fourteen highs, ordinary independence twelve, zero eight-spoke highs, maximum bare degree ten, and maximum bare high degree six. Lean verifies an incidence refutation for this configuration. The overall degree-six census supplies coverage. [Case manifest](manifest.json)

From the repository root, regenerate the incidence blueprint for the saved orientation and verify the DIMACS and artifact hashes.

```sh
python -B Order67FourteenHighMaxTenZeroMarkNoDIncidence.py --degree 6 \
  --manifest order67_zero_mark_no_d_replay/manifest.json \
  order67_zero_mark_no_d_replay/h6-first-open.jsonl
```

With the built repository dependencies on `LEAN_PATH`, check the numbered formula and binary LRAT trace.

```sh
case=order67_zero_mark_no_d_replay/case-b543f25ee6c61d50f316c98aecf45f8386a5aaf257f5376c01fb580a42698fae
lean -j1 --run Order67SequentialReplay.lean "$case.json" "$case.cnf" "$case.lrat"
```

The DIMACS has 39,063 clauses. CaDiCaL 2.1.2 produced the binary trace with `cadical -q --lrat "$case.cnf" "$case.lrat"`. The [ambient graph proof](../Order67ZeroMarkAllWidthSixXI.lean) for the all-width-six XI subcase is listed separately in the manifest.
