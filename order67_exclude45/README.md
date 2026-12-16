# Erdős 151 · Order 67 · Toward the 45-high exclusion (work in progress)

This folder collects the current research artifacts toward excluding a
22-active-vertex critical core (equivalently, excluding 45 highs in the
noncolourable, no-safe-fourteen branch). It is work in progress; the full
22-core exclusion is not yet complete.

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

## Completed order-12 scan (min degree ≥ 3)

Using nauty 2.8.9 `geng -k -D9 -d3 12 22:37 i/16` piped into
`scan.exe 12 x 0` for all 16 shards gives:

    total 5,201,521,089
    rejected by the extremal filter 5,201,513,150
    verified conflict-free orientation 7,925
    contains K3,3,3 0
    discarded by row capacity 10
    retained 4

The four retained decimal adjacency codes are in `residual12_retained.txt`.
Remaining work: eliminate these four retained residuals (including the
forced-set-free 31-edge graph `10924017205922567360`), handle residuals with
a vertex of degree at most two via extensions of `residual11_exc.txt`, and
handle the high-degree pivot cases (`d = 10, 11, 12`).

## SHA-256 of supplied data

    cb6c35ed4c62a874d0b0bd0fb0f0c05a1ac39ec34738a0d6e19db882086ddfae  links10.g6
    b47f999dcf50932ebaecf432f6e9e4511da92ef5c09d502e9b94ed1fcfbc72e0  links8.g6
    8ce29bb9f050027663b62cb4a5892826ce120ff5727399efe7f64921b63a79fd  links9.g6
    93382f6f452a175a004d043df9290a6926521b2da412d766f7e729fac9ad8d32  residual11_exc.txt
