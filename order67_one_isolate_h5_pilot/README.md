# Sole-isolate degree-five finite projection certificate

This package excludes compatible realizations of one fixed projection in the order-67 branch with fourteen highs, ordinary independence twelve, one eight-spoke isolate, maximum bare degree ten, and no `(10,6)` or `(10,7)` high. The projection contains all 746 eligible physical masks and all 410 rows from before the pair filter, over 15 sources.

The [catalogue](case-001.catalogue.json) lists the physical masks in their original order and the source, support, allowance, pairs, masks allowed, and request pools for each row. The bitsets `allows` and `requests` index the mask list from zero. The separately recorded [variable meanings](case-001.labels.json) identify the rows and masks used in the reduced formula. The [blueprint](case-001.json) encodes the [DIMACS](case-001.cnf) with 168 numbered variables and 246 clauses. Its binary [LRAT trace](case-001.lrat) has 210 actions. The [manifest](manifest.json) records the formula, trace and source hashes, the generator revision, and the toolchain.

From the repository root, run the exporter to verify the archived files and regenerate the exact Lean source in memory. This uses the Python standard library and the packaged catalogue.

```sh
python -B order67_one_isolate_h5_pilot/export.py --check
```

With `python-sat==1.9.dev15` installed, independently rebuild the catalogue from the fixed graph and spoke labels.

```sh
python -B order67_one_isolate_h5_pilot/export.py --check --verify-projection --verify-reduction
```

The optional `--verify-reduction` flag reruns both stages of the assumption-core reduction and checks the resulting ordered clause list against the archived formula. CaDiCaL 2.1.2 reproduces the binary trace with `cadical -q --lrat case-001.cnf case-001.lrat` from this directory.

With the repository root and its built Lean dependencies on `LEAN_PATH`, build the RUP checker and replay the certificate with one Lean job.

```sh
lean -j1 -o order67_one_isolate_h5_pilot/RupReplay.olean order67_one_isolate_h5_pilot/RupReplay.lean
lean -j1 --run order67_one_isolate_h5_pilot/Order67H5PilotClauseCheck.lean order67_one_isolate_h5_pilot/case-001.lrat
```

The exporter verifies that every reduced clause occurs in the original 124,504-clause formula after undoing the dense numbering. Lean checks its clause provenance, the injection extending the archived variable IDs, and the LRAT refutation of that same formula. The 210 reflected actions are RUP additions, deletions, and the final empty-clause addition. The command also compares Lean's standard parser output with the reflected actions and runs Lean's standard LRAT checker on the archive. The resulting theorem is `Erdos151.Order67.H5PilotClauseCheck.no_compatible_realization`. Its hypothesis is a compatible realization of the finite projection. The [separate ambient graph proof](../Order67SoleIsolateDegreeFiveFirst.lean) excludes the same label through a two-clause formula. A graph-to-catalogue theorem for all 410 rows is still open.
