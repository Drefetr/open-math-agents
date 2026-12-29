# 95 · Verification and provenance

## Scope

The [paper](README.md) proves the graph results. No computational exclusion is used. In particular the signed result is conditional on the indicated partial or full signing, and the two-rank site test requires a strict saving of marks. The first failure and the existence of a successful return are not formalized.

## Lean

[Exchange95.lean](Exchange95.lean) imports only `Init`. I used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with warnings treated as errors. The source compiled and the module replay passed. The four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`, with choice absent from the arithmetic report.

In `Erdos151.RamseyRelative.Exchange95` take the type of original edges, cyclic triangle incidence, a predicate `live` for edges on the retained vertices, and `sel` for original edges whose endpoints are both in the selection. In particular `sel` can include erased edges. The inputs include a predicate `link` selecting at most one edge per triangle, that positive edges originally belonged to triangles, and both signs in every touched triangle. A full signing for the last implication is needed only on edges occurring in triangles.

* `Instance.lift` proves that a selection safe in the edited graph is safe in the old graph. The edit keeps nonpositive edges on the live domain and restores each live positive link edge with no surviving opposite pair.
* `Instance.private_pair` proves that a selected link edge has a live opposite pair of nonpositive edges.
* `Instance.minority` proves the corresponding unique-sign conclusion for a full signing.
* `charge` derives the weighted bound given the original and edited order tests and the gain difference.

The interpretation on a graph, construction of the incidence data and signs, passage from Ramsey order to a selection, and all remaining deductions are paper steps.

## Finite controls

[check.py](check.py) uses only the Python standard library. It computes safety directly by testing all subsets, recomputing triangles and bare edges after each edit. These are regression controls. They supply no hypothesis to the paper or Lean.

* `signed` enumerates labelled simple $K_4$-free graphs with a triangle, all partial signings splitting every touched triangle, and every one- or two-edge designation among marked edges with no triangle containing two designated edges. It tests every retained domain at order four and the full domain at five. It checks upward safety, the surviving support pairs and the full-sign conclusion.
* `returns` uses the actual cap on all labelled five-point $K_4$-free graphs. For every marked pair it forms the full record family, tests every hit and joint cover, and checks the rank drop. It also tests root-edge erasure with restored cover labels. There are no lifts of the target size in this small run. The separate seven-point example gives an actual lift. With centres 0,1, hit 2 and cover label 3, the top 4,6 lifts by 3 only while 5 still supports 3,4. That same 5 sees both 4 and 6. This is a local example, with no order-extremality claim.
* `side` and `mixed` test the edits of §4 directly on residual graphs with triangles, with external centre neighbourhoods satisfying the local $K_4$ restrictions. The first tests one neighbourhood on five vertices. The second tests two neighbourhoods on four vertices with a restored common tip, requiring the retained part to contain no supported link edge. The test retains original bare contacts. The `crossing` count includes instances with the extra deletion between the two neighbourhoods.
* `split_sites` enumerates subsets of the copies with one through seven groups and separately checks the remaining pentagon choices for §6.
* `tips` fixes 01 at order six and enumerates labelled $K_4$-free graphs with that marked edge. It tries every nonempty choice of tips with arbitrary directions. It checks all safe sets new relative to both the original and the edge-only erasure, including sets below the target size. For a uniform choice on every tip it checks the exterior witness.

Expected output with assertions enabled follows.

~~~text
signed 4 60960 full minority pairs 594 unsigned pairs 594
signed 5 665845 full minority pairs 42400 unsigned pairs 51160
returns 5 20650 restored selections 0
seven-point lift lost its sole support OK
side 5 69040 with adjacent labels 23080
mixed 4 4438 with adjacent labels 1752 crossing 660
split pentagon profiles 1..7 OK
tips 28312 new sets 192 uniform exterior 144
~~~

## Replay

From the repository root, using Python 3.10 or later and the stated Lean installation, run

~~~bash
set -eu
d=RamseyRelative/Parallel/95-spanning
python3 -B "$d/check.py"
build=$(mktemp -d)
cp "$d/Exchange95.lean" "$build/"
(
  cd "$build"
  export LEAN_PATH="$PWD"
  lean -j1 -DwarningAsError=true -o Exchange95.olean Exchange95.lean
  leanchecker -v Exchange95
  leanchecker -v --fresh Exchange95
)
~~~

## Source

The refreshed `research/rr-94-synthesis` matched `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The pre-publication refresh still matched. Git transport failed certificate verification. I used the GitHub connector, reconstructing the exact commit and the required tree objects in an isolated sparse Git checkout. The sparse index wrote back the same root tree. Unrelated subtrees were left unmaterialized. The target branch was absent and was created at the reference. No later source movement was incorporated.

The pinned papers were read separately and their Git blob hashes checked.

| Directory under `RamseyRelative/Parallel/` | Commit | Documents |
|---|---|---|
| 94-synthesis | `87c8681278f2e15bf684953322c1deff75651eba` | README, Checks, Bridge §§1, 4, 5, 7 |
| 78-return | `c916d9f8913a85ffe64ab36710e451eb3e782f6a` | README, Returns, Packing |
| 79-tips | `eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10` | README, Equality |
| 93-twostep | `fcb01ea387cb964319f4c494297b63a7122797f7` | README §§1, 4, 6 |

To verify publication in a regular clone, run

~~~bash
base=87c8681278f2e15bf684953322c1deff75651eba
git fetch --no-tags origin research/rr-95-spanning
tip=$(git rev-parse FETCH_HEAD)
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
~~~
