# Reproduction and scope

## Inputs

The isolated sparse checkout was based on `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The GitHub connector and a Git refresh both resolved `research/rr-94-synthesis` to that commit. A separate pre-publication refresh showed no source movement and no existing `research/rr-96-split`. No other Round 8 branch supplied an input.

All readings are under `RamseyRelative/Parallel/` at the given commits.

| Folder | Commit | Reading |
|---|---|---|
| 94-synthesis | `87c8681278f2e15bf684953322c1deff75651eba` | README.md, Checks.md, Bridge.md §§1,4,5,7 |
| 78-return | `c916d9f8913a85ffe64ab36710e451eb3e782f6a` | Returns.md |
| 79-tips | `eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10` | README.md §§1–3, Equality.md |
| 93-twostep | `fcb01ea387cb964319f4c494297b63a7122797f7` | README.md §§4,6 |

The general results and all counterexamples have paper proofs. No solver or exhaustive census is a premise. The inherited cap and Ramsey bounds are used as in 94. Nothing here rebuilds the finite endpoints.

## Finite controls

Run from the repository root with Python 3.12, no dependencies.

~~~bash
p=RamseyRelative/Parallel/96-split
PYTHONHASHSEED=0 python3 -B "$p/check.py"
~~~

Observed output

~~~text
counterexample: n=23 edges=46 cap=11, checked 64 omitting rows
one-site controls 4317 including erasures 1842
small controls {'all': 1092, 'conflicts': 188, 'disjoint': 30672, 'exact': 2138, 'inputs': 793}
~~~

* [clauses.py](clauses.py) generates the raw, all-edge and declared-support systems on an unchanged old graph. It returns both implication paths when a conflict exists. Inputs use a dictionary of neighbour sets and an ordered list or tuple of roots. The code uses no external satisfiability engine.
* [check.py](check.py) independently builds the output graph, recomputes every triangle and bare pair, checks $K_4$ exclusion and tests universal restoration by direct selections. On four labelled vertices the nonempty roots are a prefix of every size and extra deletions are a disjoint suffix of every size. On five vertices it takes the first three roots and no deletion. It ranges over all labelled $K_4$-free graphs with those roots safe, hence covers other positions by relabelling. It tests every assignment disjoint across site edges. It compares the direct result with the clauses skipping precisely the old pairs bare in the output. It checks the all-edge implication and compares existence by implication paths with exhaustive truth assignments. The 188 conflicts count inputs with no all-edge assignment. They do not imply failures of comparison.
* A separate one-site control takes every labelled $K_4$-free graph on five vertices with a specified last site, and every prescribed subset of its contacts satisfying the odd-walk condition. It recomputes markings after erasures, checks every prescribed spoke is bare and directly checks safety transfer for all selections. It does not use the clause generator.
* The 23-point cap calculation branches on a frequent vertex of the forbidden-pair and forbidden-triple family. Inclusion shortens all constraints containing it, exclusion drops them. This independently checks the slot proof at sizes 11 and 12. The 64 cases are the two roots times all subsets of five optional incidences after omitting the centre. Each is checked with only its selected copy and the empty site present. Other unselected copies can only add witnesses. The reduction from arbitrary assignments is proved in [Examples](Examples.md).

## Lean

The standalone [Split96.lean](Split96.lean) used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. With matching `lean` and `leanchecker` on the path, run in a fresh temporary directory.

~~~bash
set -eu
p=RamseyRelative/Parallel/96-split
build=$(mktemp -d)
cp "$p/Split96.lean" "$build/"
(
  cd "$build"
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -o Split96.olean Split96.lean
  leanchecker -v Split96
  leanchecker --fresh Split96
)
~~~

Compilation with warnings as errors, ordinary replay and fresh replay passed. Under `Erdos151.RamseyRelative.Split96` the reports were

| Declaration | Verified content | Reported dependencies |
|---|---|---|
| `link_iff` | Supported-pair logic | propext, Classical.choice, Quot.sound |
| `tip_iff` | Common-tip distribution | propext, Classical.choice, Quot.sound |
| `two_steps` | Propagation in an abstract link | none |
| `rank_bound` | Rank arithmetic given restoration and packing | propext, Quot.sound |
| `charge` | Strict comparison arithmetic given the order bound | propext, Quot.sound |

The graph constructions, identification of supports, implication walks, induction inputs, simultaneous inequalities and equality arguments remain paper proofs.

## Two-pentagon supplement

The supplement starts from published commit `4850f8aacac729104df954a66ce439761a747bb7` on the same branch. A separate refresh of 94 still gave the original source above. [Pentagons.md](Pentagons.md) is a paper argument using the previous lemmas and the order bounds of 94. No additional Lean claim is made. From the repository root run

~~~bash
PYTHONHASHSEED=0 python3 -B RamseyRelative/Parallel/96-split/pentagons.py
~~~

Observed output

~~~text
coupled model 16 14 [15, 15] 21 14
pool incidence patterns 161 survivors 0
collision probabilities 2187
local inputs 8628 assignments 31132 relaxed 7618
~~~

* The local model verifies the two blocked rows and the shared witness by recomputing bare pairs and triangles. It maximizes the old rank in the common markings, both one-end ranks in their respective markings and the output cap by branching on a forbidden set. This model illustrates the construction at small order.
* The pool enumeration independently checks the case split in (6). It takes all nonnegative row shortfalls and excesses of within-side intersection size whose sum with the number of crossing labels is at most two. For every crossing label it gives each side a nonempty subset of the two rows, then places the distinguished corners inside or outside that list. It checks the necessary top tests from the proof. The result is about these incidence patterns only.
* The probability check directly enumerates all coin outcomes at each of the $3^7$ choices of contact probabilities for three root rows and four additional rows. It tests the site edges individually.
* The local check takes one root, two old points and one additional label per side on five vertices with all possible edges. Two further joined centres each see their own label and any subset of the two old points. It filters for $K_4$ exclusion and same-shore safety, tests all choices of subrows under the stated clauses, builds each output afresh and restores every safe selection in the indicated ambient graph. The relaxed count records assignments dropping a contact bare in $H$ but marked by its centre. This checks the logic of (5) without assuming first failure or inferring it from any finite experiment.
