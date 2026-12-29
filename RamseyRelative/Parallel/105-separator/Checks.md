# Verification and dependencies

## Reference and papers

The isolated branch is `research/rr-105-separator`. The base is `87c8681278f2e15bf684953322c1deff75651eba` on `research/rr-94-synthesis`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. Source refresh at setup and before publication returned this same SHA. The target was absent. After Git transport failed, the GitHub connector supplied the objects for an isolated path checkout. The local commit and the trees along the path were checked by Git object ID. No historical overlay, other Round 8 result, build output or modification of an input belongs to this change.

The following papers are under `RamseyRelative/Parallel/` at their own pins. The 77 synthesis and earlier project modules used here are in the base tree.

| Folder | Commit | Reading |
|---|---|---|
| 94-synthesis | `87c8681278f2e15bf684953322c1deff75651eba` | README, Checks, Bridge §§1–3 |
| 80-completion | `0fe67d50affbef0b5b46cffd2d7aa4abad9cd77a` | README §§2–4, Exchanges |
| 84-rows | `96bbc2fa43f0dc7b7ca443b39daf380518e9a474` | README §§2–3, Rows |
| 85-critical | `6e1828b8c932a7ea9dfe78d028384400a4f92ad6` | README, Contacts, RankEleven §7 |
| 86-forest | `e08a0340ed6071ec9c944cd95fa985c14a8252fe` | README §§1–3 |
| 87-twins | `44abcad368c396cfa9cc00f8f6fd1b5b5b994544` | Masks, Rows |
| 83-deficit | `c30c53012ec90dea256fc8fc9713293cc11dc0eb` | corrected neighbourhood sum |
| 89-unequal | `124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea` | six-site construction and exposures |

[README §1](README.md) uses 94's corrected 83 inequality and the intrinsic witness facts from [94 §1](../94-synthesis/Bridge.md). For the additional density bound, the precise inputs in the base are `Witness16/Screens.lean` (priceTests), `Witness16/Pressure.lean` (score_large), and `order67_lean/lowerdensity/Prices.lean` (tenStrict and slackBound). They are used as existing local degree and summation theorems on an isolated witness. The interface to 67 slots is justified by the prior ceiling of 62. No order-dependent search or new price certificate is used. Earlier imports and catalogues were left untouched and were not rebuilt. The ordinary merge, four-point step, witness return and small-rank comparison are inherited as specified in [77](../77-synthesis/Bridge.md) and [94](../94-synthesis/Bridge.md). No inference depends on the unsettled critical-family exclusions in earlier papers.

## Finite inputs and independent controls

* The 60-vertex graph is [3-13-60-1](https://www.ramseygraphs.org/graph/3-13-60-1), from [Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2603.09172). [graph60.g6](graph60.g6) encodes the adjacency matrix in graph6 order, with zero-based indices in the proof. Its SHA-256 including the final LF is `ca8ebcf46a339f30b2b4b1bd70e9f20702164284d6c756db9899fb60b9799fee`.
* The 159-vertex graph is [3-25-159-1](https://www.ramseygraphs.org/graph/3-25-159-1), from [Coniglio, Furini, Ljubić, San Segundo, Thüerauf and Traversi](https://arxiv.org/abs/2608.18769). Both checkers construct the circulant directly with steps $\pm\{1,7,11,19,24,34,36,46,52,64,69,78\}$ modulo 159.
* The database supplies constructions. All graph properties needed here are tested locally. No external Ramsey table upper bound or solver verdict is used.

Run from this directory with Python 3.10+ and a C++17 compiler supporting the GCC bit intrinsics. Tested with Python 3.12.16 and g++ 14.2.0.

```sh
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B check.py
for name in gaps cover
do
    g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror "$name.cpp" -o "$d/$name"
    "$d/$name"
done
```

[check.py](check.py) tests simplicity, symmetry and triangle freedom. It visits all independent sets in increasing order by deleting the least remaining candidate and excluding its neighbours on the recursive branch. An independent second routine works on ordinary sets and splits on inclusion or exclusion of a maximum-degree pivot. It rejects the next rank with just the cardinality cutoff. The same checks apply to the small cyclic lower bounds.

| Order | Edges | Independence | Number of tops |
|---:|---:|---:|---:|
| 5 | 5 | 2 | 5 |
| 8 | 12 | 3 | 8 |
| 13 | 26 | 4 | 39 |
| 35 | 140 | 8 | 3360 |
| 60 | 349 | 12 | 106246 |

The script tests the three displayed four-sets, all nine anchors and the global witness intersections in the input. It checks all 64 site masks, giving 17 independent choices per copy and hence $17^3=4913$ possible triples of masks. A separate Boolean test covers overlapping demands at one anchor index. The simultaneous restoration itself is proved in README §2. The script also gives the four positive minima $6,2,48,126$ in §4. Lean independently tests the finite margin inequalities.

The two C++ searches have distinct branch reductions. Both check triangle freedom. Their successful output was

```text
gaps: triangle-free, no independent 25-set
cover: triangle-free, no independent 25-set
```

1. [gaps.cpp](gaps.cpp) uses the cyclic order. For any 25-set take its 25 successive positive gaps $d_i$ summing to 159. Start at a point where the running sum of $25d_i-159$ is maximal, so every subsequent cyclic prefix has nonpositive sum. Translate that point to zero. With $k$ points already chosen including zero, the next point is at most $\lfloor159k/25\rfloor$. Enumerating increasing choices up to that bound therefore retains a translate of every possible independent 25-set. At each choice the pool loses all earlier candidates and the chosen point's neighbours.
2. [cover.cpp](cover.cpp) only translates one point to zero. It greedily partitions the pool into cliques by repeated neighbourhood intersection. The first $i$ classes can supply at most $i$ points. If completed classes plus remaining points cannot supply the requested number, the branch fails. Otherwise branch in reverse order on the last selected point. It must be in a class numbered at least the requested size. Remove all later candidates and its neighbours, then recurse for one fewer. Both routines use three unsigned 64-bit words with all unused high bits clear.

These are exhaustive finite checks for the stated graphs. No search over all separators or all Ramsey extremizers is used.

## Lean scope

[Separator105.lean](Separator105.lean) imports only `Init`. With Lean 4.33.1 the following completed, including ordinary and fresh replay.

```sh
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Separator105.lean "$d/"
cd "$d"
export LEAN_PATH=.
lean -j2 -DwarningAsError=true -o Separator105.olean Separator105.lean
leanchecker --verbose Separator105
leanchecker --fresh --verbose Separator105
```

The five printed declarations use at most `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Checked implication |
|---|---|
| `rank_twelve` | Positive support and the two aggregate inequalities imply $N\le61$. |
| `exposure_margin` | The indicated floor on $n$ and the parity split imply (3), with kernel computation for $15\le l<48$ and an identity thereafter. |
| `strict_gain` | Given the lower bound on the target order and the construction at a winning margin, the gain is at least 75. |
| `cut` | The ceiling and gain contradict the equality at fifteen. |
| `erasure` | Saturation and the two loss changes from the fixed-contact inequalities in Rows §4. |

The graph arguments, construction, inherited inequalities and their application to actual shores are paper mathematics. The finite executables are separate from the Lean proofs. No new axiom or unproved Lean declaration is introduced.
