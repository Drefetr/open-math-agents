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
* [check.py](check.py) independently builds the output graph, recomputes every triangle and bare pair, checks $K_4$ exclusion and tests universal restoration by direct selections. On four labelled vertices the nonempty roots are a prefix of every size and extra deletions are a disjoint suffix of every size. On five vertices it takes the first three roots and no deletion. It ranges over all labelled $K_4$-free graphs with those roots safe, hence covers other positions by relabelling. It tests every assignment disjoint across site edges. It compares the direct result with the clauses skipping precisely the old pairs bare in the output. It checks the all-edge implication and compares existence by implication paths with exhaustive truth assignments. The 188 conflicts count inputs with no all-edge assignment, not failures of comparison.
* A separate one-site control takes every labelled $K_4$-free graph on five vertices with a specified last site, and every prescribed subset of its contacts satisfying the odd-walk condition. It recomputes markings after erasures, checks every prescribed spoke is bare and directly checks safety transfer for all selections. It does not use the clause generator.
* The 23-point cap calculation branches on a frequent vertex of the forbidden-pair and forbidden-triple family. Inclusion shortens all constraints containing it, exclusion drops them. This independently checks the slot proof at sizes 11 and 12. The 64 cases are the two roots times all five optional incidences after omitting the centre. Each is checked with only its selected copy and the empty site present. Other unselected copies can only add witnesses. The reduction from arbitrary assignments is proved in [Examples](Examples.md).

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
