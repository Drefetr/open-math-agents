# Round 7 verification

## Inputs and scope

The published [Round 6 source](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210) has tree `74de6b7f5a1b0aa5eb8c25ea9841e05582e2ac91`. [Sources.json](Sources.json) records **16 heads, 18 commits and 102 final additions**. Every chain starts at this source. No participant is missing or diverged. No unrelated path is included. Two chains have supplements.

* [85 initial](https://github.com/Drefetr/open-math-agents/commit/150c473b32a8ba705c730c43957d360f29292810) → [rank-eleven supplement](https://github.com/Drefetr/open-math-agents/commit/6e1828b8c932a7ea9dfe78d028384400a4f92ad6)
* [91 initial](https://github.com/Drefetr/open-math-agents/commit/e62aeba29675886dd8975ced92145e3a7caf1a89) → [four-top supplement](https://github.com/Drefetr/open-math-agents/commit/3778ff131de1949b36fceb777a18c68e78fb1c91)

A final GitHub refresh matched all seventeen source and participant references. [stage.py](stage.py) verifies the Round 6 tree, checks its synthesis files before loading the prior staging code, stages the older pins and the 77 directory itself, checks each new parent and changed path, restricts modes to ordinary files or executables, and compares each exported file against its pinned Git blob and mode. Only the participant folders are exported. [Stage.txt](Stage.txt) is the final Round 7 part of the log. The overlay is temporary. No imported research branch is merged into the checkpoint.

## What was run

**Finite evidence.** [Controls.txt](Controls.txt) is the checked output of all 19 participant Python programs, a second pass of 91's audit with `--full` and [the joint checks](check.py). Assertions were enabled. No optimization or solver oracle enters any exclusion.

* A separate implementation groups the currently available vertices into greedy cliques, chooses possible members in reverse order and prunes when too few cliques remain to reach the target. Each independent set can use at most one member of a clique. At the target it verifies no larger continuation and counts all attaining sets. It checks graphs of orders 22, 27, 35, 45, 52, 58 and 63, including symmetry, looplessness and triangle freedom. At 52 it decodes the graph6 data of 84, compares the labelled graph with the lists of 85 and recovers 283 edges and 11,303 maximum sets of size eleven. These are positive examples. No database upper bound is used.
* The joint checks reevaluate the domain inequalities over all permitted degrees, bare counts, marked counts, support sizes and even excesses in the projected ranges. The extension table is a **paper input**. The five-point local obstruction, the six-edge exposure, contact costs, separator arithmetic and the ordinary/prepared recursion are checked separately. No search for cap-specific prices is involved.
* The site test covers all labelled $K_4$-free graphs on five vertices and every intrinsically safe selection in the applicable size ranges, for both group constructions, with the mandatory shared contacts removed. There are 20,512 instances, including 3,110 with positive spoke count. It recomputes bare edges, checks the mark inequality, and maximizes over the permitted sites for each safe old part. This is a control for the general proof in §5.
* In [91, Four §4](https://github.com/Drefetr/open-math-agents/blob/3778ff131de1949b36fceb777a18c68e78fb1c91/RamseyRelative/Parallel/91-redirect/Four.md), the seven-row, four-top case without a common point uses two different support enumerations. The degree search and incremental support search both give 91 shapes after the quartet cuts, 70 with admissible labels. The full run has 226,380 labelled instances and 96 residues. A third check reuses the degree search only for shapes and required label unions, assigns all top labels again without quotienting, and tests the spare-anchor certificates by set operations. It obtains the same 96. In each, all recorded multiplicities are saturated and a three-use point has two partners missing the same top. The minimum-collision exchange then contradicts the fixed injection for that top. The Hall reduction, pruning, exchange and the other common-point cases are paper arguments. The computation does not exhaust arbitrary triangle-free graphs.
* The site checks in 86 and 89–93 have different scopes. Examples test particular graphs. Profile exhaustions test literal rows and simultaneous choices for the specified constructions. In particular the twelve-site obstruction in 90 is specific to its permitted rows. In 91 one bijection must work across the whole table. In 92 a third disjoint outer row requires an exchange between tops, beyond the finite table. In 93 the four-group table and 256 path masks do not imply a universal two-step gain.

**Fresh Lean evidence.** [lean.py](lean.py) built the 33 participant modules, [Joint94.lean](Joint94.lean) and 44 earlier local modules for the shared imports. All were compiled from their staged sources using Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), with warnings as errors. The mathlib checkout was at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependency manifest. Builds used fresh directories, the inherited temporary Capacity patch and checked source manifests. The 78 mathlib group, 91's standalone `Four.lean` and the shared group were isolated. In particular 93's `Audit69` imports use the earlier 48 module named `Four`. Placing both in one flat directory would shadow a dependency.

All groups passed individual `leanchecker` runs and aggregate `leanchecker --fresh` replays. The [log](Lean.txt) reports 16, 4 and 115 new axiom reports respectively, **135** in total including four for 94. The script checks the report counts, names and axiom lists against `propext`, `Classical.choice` and `Quot.sound`. Some files use separate audit modules. A report is a dependency check on the named declaration, not a formalization of the accompanying article.

| Formal result | Scope |
|---|---|
| 78–82 | Ordered packing, returns, local coverage, erasure and slot tests, weak contacts and wheel calculations. The global host reductions and incidence classification retain paper inputs. |
| 83–88 | Safe unions and assignments, row and order arithmetic, cuts, contact and projection lemmas, abstract tree composition, twin and trace bounds. Constructing the incidence data and the full prepared merge remain paper arguments. |
| 89–93 | Exposure and path tests, matched refills, four-top arithmetic, independent-addition construction and consequences, and four-group profile facts. Check each named hypothesis in the pinned source. |
| 94 | In `Erdos151.RamseyRelative.Gap.Round94`, `six_gain` and `seven_gain` use the actual Ramsey merge with the indicated graph lower bounds as inputs. `leaf_charge` proves the deficit envelope. `high_degree` rules out the degree-eight secant inequality given $p\ge12$ and $M(12)\ge58$. |

**Inherited and external evidence.** The witness order/excess and small-support inequality are the existing [Cap18 inputs](../../../Cap18Research/Lean134/sources/WitnessProject.lean). We inspected the hypotheses, without rebuilding that separate development. Likewise the local edit-cost chain is inherited from [77's verification](../77-synthesis/Checks.md). It is outside this round's dependency closure. The 82 incidence argument uses Robertson, Seymour and Thomas, [*Permanents, Pfaffian orientations, and even directed circuits*](https://arxiv.org/pdf/math/9911268), Annals of Mathematics 150 (1999), Theorems 1.1 and 6.8(ii) ⇒ (iv), for the reduction of a simple Pfaffian brace to the planar, Heawood or trisum cases. The matching and contraction arguments in [82](https://github.com/Drefetr/open-math-agents/blob/584d471f57afe5082057864ff2a36494340a0f9a/RamseyRelative/Parallel/82-incidence/Matching.md) supply the hypotheses. No other conclusion here depends on that classification.

The order needed for induction must still be checked **after** peeling. For an induced remainder of order $n-L$ and cap $C-j$ the unsignable deficit applies only if a witness survives there. At order $M(r)$ one obtains a forced intrinsic $r$-set after fewer than $\Delta(r)$ deletions by comparison at $r-1$. At exactly $\Delta(r)$ that argument no longer forces the set. In modified graphs recompute markings and cap first. In particular the order comparison gives no prescription for old traces.

## Reproduction

Use a checkout of `research/rr-94-synthesis` with the pinned histories available, Python 3.12, Bash, Git, GNU patch and coreutils. The first run requires no Lean toolchain. The staging destination must be unused. Fetch the earlier branches as well for the recursive staging check.

~~~bash
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
s=RamseyRelative/Parallel/94-synthesis
bash "$s/replay.sh"
~~~

To inspect any later upstream changes use `python3 -B "$s/stage.py" --snapshot | diff -u "$s/Sources.json" -` after fetching. Replays always use the pinned objects. For the full run prepare a clean mathlib checkout and its module caches with the pinned toolchain.

~~~bash
work=$(mktemp -d)
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
python3 -B "$s/stage.py" "$work/input"
par="$work/input/RamseyRelative/Parallel"
mapfile -t imports < <(grep -h '^import Mathlib[.]' "$par"/78-return/*.lean | awk '{print $2}' | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$s/replay.sh" --lean "$math"
~~~

The controls and Lean stages were run separately here. The combined command runs both and compares their transcripts to the stored Linux logs. A different platform or toolchain can change the version banner. No build products are committed.
