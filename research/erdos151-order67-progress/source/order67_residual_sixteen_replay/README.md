# Order-sixteen density certificate

The Lean declaration `Erdos151.Order67.residual_sixteen_edges_ge_60` gives the lower bound of 60 edges for a `K₄`-free graph on `Fin 16` whose complement is also `K₄`-free.

In an assumed counterexample with at most 59 edges, the minimum degree is seven. The checked graph projection labels the root's eight nonneighbors and seven neighbors by the triangle-free atlases and supplies the crossing-edge budget, degree bounds, and pair and independent-triple conditions. The certificate covers 527 legal width vectors over 27 atlas pairs with 160 checked selected-row witnesses. The case proof uses explicit neighbor relabelings that Lean verifies and checks against every allowed width vector.

The witness entries for `S215/N70` check 10 and `S215/N56` check 12 give the first-row mask partitions and the exact Lean modules that verify them. Lean checks that the listed buckets cover every first-row option and derives the same full witness statement in each case.

`manifest.json` records the theorem, axiom audit, numbered atlas pairs, candidate widths, selected row orders, triples, bucket masks, and Lean sources in dependency order. Its SHA-256 source hashes use UTF-8 with LF line endings. The external dependency digests record the compiled shared modules used for the checked run.

## Replay

Build the repository's shared Lean dependencies with the compiler recorded in `manifest.json`. Include their `.olean` directories on `LEAN_PATH`. The first four bundled sources build the order-sixteen support layer. Run these commands from the bundle directory.

```powershell
python replay.py --verify-only
python replay.py --lean path/to/lean.exe
```

The replay compiles the bundled Lean sources and prints the axiom audit for the final theorem. The original check used one logical CPU. The default output folder is `build/`.

The portable emitters and their integer input data are in `regeneration/`. Supply the repository's `Order67TriangleFreeAtlasEightCertificate.json` when regenerating the standalone checks and the two bucket replacements.

```powershell
$atlas = 'path/to/Order67TriangleFreeAtlasEightCertificate.json'
python regeneration/emit_sixteen_certificates.py --atlas $atlas --cached
python regeneration/emit_sixteen_bucket_recovery.py --atlas $atlas --outside 215 --neighbors 70 --witness-index 10 --chunk-size 5 --output recovered-s215-n70
python regeneration/emit_sixteen_bucket_recovery.py --atlas $atlas --outside 215 --neighbors 56 --witness-index 12 --chunk-size 5 --output recovered-s215-n56
```

Regeneration emits individual witness and case modules. `Lean/` contains the actual checked batched import closure.

## Matching candidate

Deleting vertex 16 from the Paley graph on 17 vertices gives a candidate with 60 edges. A separate native enumeration found zero four-vertex cliques and zero four-vertex independent sets in that graph. The bundle certifies the lower bound.
