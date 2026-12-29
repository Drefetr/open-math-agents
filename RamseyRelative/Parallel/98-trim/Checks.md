# Reproduction and scope

The refreshed `research/rr-94-synthesis` head and the isolated checkout
base were both `87c8681278f2e15bf684953322c1deff75651eba`, tree
`05d868069cad3235d1ec9783d77e9770db1e0292`. A second source check during
the work gave the same SHA. The destination `research/rr-98-trim`
was absent. Only `RamseyRelative/Parallel/98-trim/` is added.
The source files and separate paper inputs were read directly at
their pins and checked against Git blob IDs. No Round 8 peer is used.

| Study | Pin | Inputs |
|---|---|---|
| 94 | `87c8681278f2e15bf684953322c1deff75651eba` | README.md, Checks.md, Bridge.md §§1, 4–5 |
| 78 | `c916d9f8913a85ffe64ab36710e451eb3e782f6a` | README.md §2, Packing.md |
| 79 | `eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10` | README.md, Equality.md |
| 88 | `4f8319fed8d87877231256b06322bb32817669b1` | Gap.md §1 |
| 93 | `fcb01ea387cb964319f4c494297b63a7122797f7` | README.md §§1, 4, 6 |

## Paper inputs

The [report](README.md) uses the site profiles of 93 and 94 and the
least-cap results specified there. The [density proof](Density.md)
uses small-order signability from the inherited intrinsic witness
theorem. The theorem's hypotheses are on a minimal unsignable subgraph
of a finite $K_4$-free graph. Its separate development was not rebuilt.
The returns of 79 give applications when they attain the required loss.
No existence or compatibility of optimal hits, covers or old traces
is inferred from an order bound.

## Finite controls

Run from the repository root with Python 3.12.16 or compatible Python 3.

~~~bash
s=RamseyRelative/Parallel/98-trim
python3 -B "$s/check.py"
~~~

~~~text
K4-free graphs / strip checks / means / strict best trims 958 9580 5748 1140
link extensions / surviving local types 215 [(2, (3, 3)), (4, (2, 2, 2, 2))]
copy and last-support checks 56
degree profiles ruled out after preliminary inequalities 499
ordinary floors 20 20 18 17
joint floors, x = 2 (51, 32, 28, 31)
joint floors, x = 3 (28, 26, 24, 23)
~~~

* Compare safe families before and after a choice of ordinary and
  supported stripping at every root of each labelled five-vertex
  $K_4$-free graph. For every deletion size, compare the binomial
  formula to the sum over all deletions. Count cases where the best
  deterministic deletion strictly improves on the mean.
* Fix a shortest odd cycle in cyclic order and add all allowed edges
  on up to two extra vertices through order seven, including the plain
  seven-cycle. Test bipartiteness after each single deletion and
  recover the local alternatives in §4. This is an independent control
  of a paper classification, without quotienting the extras.
* On two pentagons with one possible shared exterior witness, vary its
  contacts and test joint erasure, safe traces, copy counts, deleting
  all copies of a group and deleting the old witness. Site edges are
  omitted here since they contribute no marks. The site profiles
  themselves are inherited.
* The density control enumerates degree excess partitions for every
  smaller candidate count, cut size and number of high degrees surviving
  the preliminary bounds. It varies the largest exterior group and
  one-inside triangle count directly. The paper substitution and the
  kernel calculation use convexity instead. The two floor calculations
  enumerate sorted tuples through the claimed sums, including equality.
  They check necessary arithmetic only. No solver or timeout is a premise.

## Lean

The module imports only Init. With Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) on PATH, run

~~~bash
set -eu
s=RamseyRelative/Parallel/98-trim
build=$(mktemp -d)
(cd "$s" && lean -j 2 -DwarningAsError=true -o "$build/Trim98.olean" Trim98.lean)
(cd "$build" && LEAN_PATH="$build" leanchecker -v Trim98)
~~~

Compilation with warnings as errors and the module replay passed.
All six axiom reports are contained in `propext`, `Classical.choice`
and `Quot.sound`. In `Erdos151.RamseyRelative.Trim98`,
`peel` proves safety transfer for edge traces and a family of triangle
clauses. It requires the positive edges to have old support and both
signs on each touched intact clause. `ledger` and `budget` prove the
accounting implications from explicit counts. `density_rows` checks
the fourteen reduced arithmetic rows by kernel reduction.
`three_rows` and `four_rows` close the corresponding one-deletion
arithmetic. The graph constructions, incidence arguments, seven-edge
cut lemma and extraction of these numerical hypotheses remain paper
proofs.

## Published diff

~~~bash
base=87c8681278f2e15bf684953322c1deff75651eba
git fetch --no-tags origin research/rr-98-trim
tip=$(git rev-parse FETCH_HEAD)
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
~~~
