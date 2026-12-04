# Zero-mark six-spoke grade-ten certificates

This exclusion concerns order 67, fourteen highs, ordinary independence twelve, and maximum bare degree ten. The case has no eight-spoke high and no `(10,7)` high. It excludes the type `(10,6)`.

The starting bare ten has a local XI or XII by the checked terminal ranks. At XII the four retained lows are bare to their center alone among highs. The XI census reduces to one typed configuration with an empty required low-mask pool. The XII census produces 903 distinct typed configurations. Pairing and mask propagation exclude 848. All 55 remaining configurations have a reduced incidence blueprint, its exact DIMACS encoding, and an LRAT refutation. [Terminal ranks](../Order67IsolatedDRanks.lean) · [Exclusive retained lows](../Order67ZeroMarkDExclusivity.lean) · [Physical mask witnesses](../Order67ActualLowMaskWitnesses.lean)

Generate the ordered rooted receipts and replay their incidence checks.

```sh
python -B Order67FourteenHighMaxTenZeroMarkDRoots.py 11 zero-mark-d-xi.jsonl
python -B Order67FourteenHighMaxTenZeroMarkDRoots.py 12 zero-mark-d-xii.jsonl
python -B Order67FourteenHighMaxTenZeroMarkDIncidence.py 11 zero-mark-d-xi.jsonl
python -B Order67FourteenHighMaxTenZeroMarkDIncidence.py 12 zero-mark-d-xii.jsonl --manifest order67_zero_mark_d_replay/manifest.json
```

The case number is the zero-based index within the 903 oriented XII representatives. The incidence replay checks that the archived clauses and cardinality requests are a multiset subcollection of the regenerated blueprint. It compares the DIMACS bytes and checks the artifact hashes. Lean compares the numbered formula against its sequential encoding and checks the trace.

```sh
lean -j1 --run Order67SequentialReplay.lean order67_zero_mark_d_replay/case-0006.json order67_zero_mark_d_replay/case-0006.cnf order67_zero_mark_d_replay/case-0006.lrat
```

The manifest lists all cases and exact hashes together with the generator revision and toolchain versions. [Manifest](manifest.json)
