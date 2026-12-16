# Erdős 151 · Order 67 · 45-high research inputs

These are the initial research artifacts. The [computer-assisted 45-high proof](../order67_exchange45/Order67Exclude45.md) uses a separate order-12 census. It does not claim a general 22-core exclusion or a complete Lean proof.

## Contents

- `Order67Core22.lean` — Lean 4.33.1 formalisation of the colouring extension
  rule, the general residual edge identity and the order-22 specialisation.
  Compiles with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `scan.cpp` — residual checker for headerless graph6 input on 10–12 vertices.
  It independently verifies every conflict-free orientation witness and
  implements the extremal-pivot necessary filter for the 12-vertex,
  all-degrees-8/9 residual.
- `links8.g6`, `links9.g6`, `links10.g6` — complete triangle-free graph
  catalogues at orders 8, 9 and 10 produced with nauty 2.8.9 `geng -t`.
- `residual11_exc.txt` — 1001 labelled exception lines (`P code` or `X code`)
  from an exhaustive order-11 run after `orient(-1,1500)` and
  `orient(-1,30000)`: 360 `P` and 641 `X`.
- `make_extensions.py` — constructs degree-≤2 extensions of 11-vertex
  exceptions on 12 vertices.
- `prune.cpp` — experimental partial-graph `geng` prune hook for the local
  link-signature invariant (not used for the final scan).
- `residual12_retained.txt` — the four retained 12-vertex graphs from the
  completed min-degree-≥3 scan described below.

## Superseded order-12 scan (min degree ≥ 3)

The following counts are historical only. The original Bloom table was
indexed out of bounds and the old encoding did not support all 66 bits.
See ../order67_exchange45/README.md for the replacement tests, corrected
scanner and link to the new census. The four individual retained graphs have
been excluded, as have the small-degree extensions.

Using nauty 2.8.9 `geng -k -D9 -d3 12 22:37 i/16` piped into
`scan.exe 12 x 0` for all 16 shards gives:

    total 5,201,521,089
    rejected by the extremal filter 5,201,513,150
    verified conflict-free orientation 7,925
    contains K3,3,3 0
    discarded by row capacity 10
    retained 4

The four retained decimal adjacency codes are in `residual12_retained.txt`.
## SHA-256 of the Git blobs (LF)

    162cd507b93e74307ed9e88052da7bfb6f68e6cfeae6ccd2254c949c84ce0214  links10.g6
    25ef89391c8de758e689783e1b930edd36e5fe8c2c4963e4e9821f6b44eee829  links8.g6
    8ce29bb9f050027663b62cb4a5892826ce120ff5727399efe7f64921b63a79fd  links9.g6
    79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e  residual11_exc.txt
