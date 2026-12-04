# Sole-isolate six-spoke grade-ten certificates

These certificates concern the order-67 branch with fourteen highs, ordinary independence twelve, and maximum bare degree ten. The branch has one eight-spoke high, a bare high isolate, and no `(10,7)` high. The proof rules out any `(10,6)` high in this branch.

The written reduction forces some `(10,6)` terminal to choose the isolate. The rooted census excludes its eleven-vertex options and supplies 528 rooted typed configurations from the twelve-vertex options. Pairing and mask pruning exclude 513 configurations. The fifteen remaining configurations have archived incidence refutations. Their case numbers refer to the zero-based order of the 528 representatives.

Each case contains a semantic JSON blueprint, its numbered DIMACS formula, and a CaDiCaL LRAT trace. The blueprint retains a subset of the necessary clauses and guarded cardinality requests generated for that case. The incidence replay checks membership in the generated multiset. Lean checks the sequential encoding against the DIMACS and validates the LRAT trace against that formula. The manuscript gives the graph arguments that justify the finite case enumeration and the incidence inputs. [Proof manuscript](../Erdos%20151%20Order%2067%20Proof.md)

From the repository root, regenerate the census and verify the incidence artifacts.

```sh
python -B Order67FourteenHighMaxTenOneIsolateDRoots.py --audit --output sole-isolate-d-roots.jsonl
python -B Order67FourteenHighMaxTenOneIsolateDIncidence.py sole-isolate-d-roots.jsonl --archive order67_one_isolate_d_replay --manifest order67_one_isolate_d_replay/manifest.json
```

With the repository's Lean dependencies on `LEAN_PATH`, replay a listed case.

```sh
lean -j1 --run Order67SequentialReplay.lean order67_one_isolate_d_replay/case-018.json order67_one_isolate_d_replay/case-018.cnf order67_one_isolate_d_replay/case-018.lrat
```

The manifest gives the case list, file hashes, tool versions, and census fingerprints. [Manifest](manifest.json)

Case 482 stores its LRAT in gzip form. Decompress it before passing it to Lean. The manifest also gives the SHA-256 of the decompressed trace.
