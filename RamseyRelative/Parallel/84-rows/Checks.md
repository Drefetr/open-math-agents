# Verification and provenance

## Base and scope

Repository [Drefetr/open-math-agents](https://github.com/Drefetr/open-math-agents). The reference and actual base are both [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210), tree `74de6b7f5a1b0aa5eb8c25ea9841e05582e2ac91`. The refreshed `research/rr-77-synthesis` pointed there. A later source check before publication showed no change. The assigned branch `research/rr-84-rows` and directory `RamseyRelative/Parallel/84-rows/` were absent. Only this directory is added.

Direct Git transport failed certificate validation. The GitHub connector supplied the Git objects for an isolated partial checkout. The commit, the root and three successive trees down to `77-synthesis` and the selected source blobs were hash-checked locally with Git. Other streams were read only at their pins. Publication uses a branch created at the exact base and a tree based on the complete published base tree. No staged overlay or prebuilt project module is required.

| Input | Pin and files |
|---|---|
| [77-synthesis](../77-synthesis/README.md) | Base above, README, Bridge and Checks |
| [61-critical](https://github.com/Drefetr/open-math-agents/tree/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical) | `65c7c0d59dff685cf7f57bc167385a6d3b358608`, README and Rank |
| [62-component](https://github.com/Drefetr/open-math-agents/tree/ceac67b2c8108d0a61ed51ccf066d4833bc597e2/RamseyRelative/Parallel/62-component) | `ceac67b2c8108d0a61ed51ccf066d4833bc597e2`, README and Local |
| [63-cuts](https://github.com/Drefetr/open-math-agents/tree/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts) | `d14140d844702593c9aad92b248ca8e4cbdc2b38`, Cuts and Tops |

[Rank](Rank.md) links the predecessor link lemma and the intrinsic witness input separately. We use the existing intrinsic theorem at its stated interface. Its dependency chain and the earlier Ramsey merges are not recompiled here.

## Finite input

[`kolodyazhny52.g6`](kolodyazhny52.g6) contains the graph6 data for [3-12-52-1](https://www.ramseygraphs.org/graph/3-12-52-1) in the Ramsey Graph Repository. The repository attributes the construction to M. Kolodyazhny, *New lower bounds of the Ramsey numbers R(3,12) and R(3,13)* (2015). The input is the ordinary graph6 string in that entry, using its original vertex order, with one LF. Its SHA-256 digest is `a3f427814ca1cefc79c2f698c423d72d14fe46e5fa1ed26411e0f33087236f62`.

[`check52.py`](check52.py) verifies the graph directly, with two decoders and two searches using only the Python standard library.

1. Read columns in sequence into bit masks. Check that adjacent vertices have disjoint neighbourhoods. Enumerate every independent set by adding points in increasing order and excluding their neighbours.
2. Read bits by pair offset. Check every triple for a triangle. In the complement enumerate maximal cliques by Bron–Kerbosch with pivoting. Every independent set extends to a maximal one in the original graph. At each step a maximal completion must contain the pivot or some vertex outside its neighbourhood, or it could be enlarged by the pivot. Moving processed choices into the excluded set avoids repetitions.

Both runs find 52 vertices, 283 edges and independence exactly eleven. Counts by size starting at zero, through size twelve, are

```text
all      1 52 1043 10750 63897 232202 530788 767882 691176 368199 103478 11303 0
maximal  0  0    0     0     0      0      0      7     83   1223  17278 11303 0
```

Both check that every larger count is zero as well. This proves $M(11)\ge52$ without any claim of optimality. No search over putative failing hosts or abstract row systems enters the proof.

## Lean scope

Use Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The four independent modules import only Std.

| Module | Checked statement | Inputs still supplied on paper |
|---|---|---|
| [Slots84](Slots84.lean) | `Graph.one_point`, `Graph.one_column`, `Graph.top_contacts`, including the double count | Blocking and pairwise adjacency of competing replacements at an actual top |
| [Rank84](Rank84.lean) | `rank11_order` for any finite list of witness records, including the case split and sum | Graph-to-record construction, extension bound, two local contact bounds, neighbour sum, triangle count and excess |
| [Rows84](Rows84.lean) | `common_top` and `exclusive_edge` | Symmetry, independent rows, avoidance of independent sets and the pair hit |
| [Cut84](Cut84.lean) | `separator` including necessary equality conditions, and `eight` | Order and rank inequalities including the extra site |

The comparison, graph augmentations, graph6 verification, Hall application, smaller budgets in Rank §5 and transfer to the fifteen-label equality are outside these Lean statements. There is no new solver premise. The source does not modify previous imports or certificates.

From the repository root run the following. The full replay includes the independent graph checks, compilation with warnings as errors, eight axiom reports and a fresh kernel replay of a temporary module importing all four files. Only `propext`, `Classical.choice` and `Quot.sound` are permitted by the audit. All builds are temporary.

```bash
d=RamseyRelative/Parallel/84-rows
python3 -B "$d/check52.py"
bash "$d/replay.sh"
```

With the published history fetched, inspect the entire change using

```bash
base=2769369847204c86047042aa5c5c99864268f210
tip=origin/research/rr-84-rows
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
```
