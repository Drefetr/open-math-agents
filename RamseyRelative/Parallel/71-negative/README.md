# An adjacent negative sender

[Pattern forcing](Pattern.md) uses the separated senders to extend any finite K₄-free graph with a prescribed good signing. The old graph stays induced, and every good signing restricts on its edges to the prescription or its global inverse. Both extend.

[Separated senders](Separated.md) extends this result using 72’s chains. For every natural distance, it constructs both polarities and proves exactly which ordered signal assignments extend.

[Negative71.lean](Negative71.lean) proves `Price58.R6.adjacent_negative` without premises. It gives a finite graph with a good symmetric Boolean signing, no four-clique, and distinct vertices $v,x,y$ with $vx,vy$ present and $xy$ absent. Every good signing gives $vx$ and $vy$ opposite signs. In fact $v$ is the **only** common neighbour of the tips.

## Using the result in 72

Import `Negative71` from the [standalone commit](https://github.com/Drefetr/open-math-agents/commit/49b208726eb91ff66de7c16195fd9685207c13e0) or any later commit on this branch. The theorem has type

```lean
∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph U) (v x y : U),
  Negative.Sender G v x y
```

In `Price58.R6`, the witness `h : Negative.Sender G v x y` provides the following.

| Field or theorem | Use |
| --- | --- |
| `h.four` | `Walk.FourFreeOn G Finset.univ` |
| `h.hubLeft`, `h.hubRight`, `h.tips` | $v\ne x$, $v\ne y$, $x\ne y$ |
| `h.leftEdge`, `h.rightEdge`, `h.gap` | $vx,vy$ are edges and $xy$ is absent |
| `h.onlyHub z xz yz` | $z=v$ whenever $xz,yz$ are edges |
| `h.signable` | `Walk.Signable G` |
| `h.forces c sym good` | `c v x ≠ c v y` for any symmetric triangle-splitting colouring |
| `h.extend p q opp` | Given $p\ne q$, a symmetric triangle-splitting colouring with the two specified values, using global inversion if needed |

A separately compiled example keeps the graph fixed before specifying either orientation.

```lean
import Negative71
open Price58 Price58.R6

example :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : Graph U) (v x y : U),
      Negative.Sender G v x y ∧ ∀ p : Bool,
        ∃ c : U → U → Bool, (∀ a b, c a b = c b a) ∧
          (∀ a b d, G.adj a b → G.adj b d → G.adj d a →
            ¬ (c a b = c b d ∧ c b d = c d a)) ∧ c v x = p ∧ c v y = !p := by
  obtain ⟨U,fin,dec,G,v,x,y,h⟩ := adjacent_negative
  exact ⟨U,fin,dec,G,v,x,y,h,fun p => h.extend p (!p) (by cases p <;> decide)⟩
```

`Negative.of_amplification` takes a single explicit premise, `Negative.FibreAmplification`. For every finite four-clique-free graph with a proper map to five labels, this gives a finite four-clique-free graph with a proper map to those labels. For every symmetric Boolean colouring of the latter, there must be an injective label-preserving induced embedding of the former and one symmetric palette describing all its edge colours. The [audit transcript](Replay.txt) prints the entire input and output definitions. The unconditional theorem supplies this premise directly with `Price58.R6.amplify` from 70. The local name is nested under `Negative` to leave the shared namespace available.

## Shared interface for 72 and 76

[NegativeContract71.lean](NegativeContract71.lean) imports `Negative71` and the pinned `R6Contracts`. The standalone module continues to require only `Partite70`.

* `Price58.R6.Negative.makeNegative : Contracts.MakeNegative` takes the shared `Contracts.FibreAmplification` and produces `Nonempty Contracts.NegativeSender`.
* `Price58.R6.Negative.contract` takes the same input and returns the shared sender paired with its stronger certificate. The shared order $(S.x,S.y,S.z)$ is $(x,v,y)$ in the standalone notation. Symmetry reverses the first edge. All vertex types, instances and the graph are unchanged.
* `Price58.R6.Negative.realised` supplies 70's proof directly. In a proof, `obtain ⟨S,h⟩ := Price58.R6.Negative.realised` gives `S : Contracts.NegativeSender` for the core constructor and `h : Negative.Sender S.H S.y S.x S.z` for inversion and uniqueness of the common neighbour.

The following examples were compiled against the [shared interface commit](https://github.com/Drefetr/open-math-agents/commit/60eb1d0e0464b3f8a318a0646bf192a81b437d6a). The second illustrates the hand-off to 72 with its construction explicitly assumed.

```lean
import NegativeContract71
open Price58 Price58.R6

example : Nonempty Contracts.NegativeSender :=
  Negative.makeNegative amplify

example (mk : Contracts.MakeCore) (h : ℕ) (hp : 0 < h) :
    Nonempty (Contracts.CoreKit h) := by
  obtain ⟨S, _⟩ := Negative.realised
  exact mk S h hp
```

The downstream [Core72 at 44376137](https://github.com/Drefetr/open-math-agents/blob/443761377a77f9f7e604d3e474b506a41a76d6e2/RamseyRelative/Parallel/72-core/Core72.lean) became available during the audit. A separate temporary build compiled its six implementation modules and checked the following application with Lean and leanchecker. Its axiom report contained only the same three standard axioms. This check sits outside the 71 replay to keep the import direction from 72 to 71.

```lean
import NegativeContract71
import Core72

open Price58.R6
theorem Price58.R6.handoff71 (h : ℕ) (pos : 0 < h) : Nonempty (Contracts.CoreKit h) := by
  obtain ⟨S, _⟩ := Negative.realised
  exact makeCore72 S h pos
#print axioms Price58.R6.handoff71
```

## Why the construction works

1. **Seed and initial colouring.** Use disjoint copies indexed by all maps from three positions to five labels and all maps from five labels to five labels. Suppress edges with equal endpoint labels. The injective indices contain all required triangles and permuted figures. Redundant indices merely give subgraphs of the same shapes. Apply 70 once to the entire union. On the amplified graph sign each edge by whether the labels differ by one modulo five up to sign. Every triangle projects to three distinct labels and the two colour classes on the labels are pentagons.
2. **A forced figure for every good signing.** Restrict to one homogeneous induced copy. Its triangles make the common palette a good colouring of $K_5$. At label zero three spokes of one sign would force the opposite triangle. Each sign therefore occurs twice. The edges between the two pairs of neighbours form complementary matchings. The proof chooses an ordering of these pairs and checks the ten signs on the walks $0,1,3,2,4,0$ and $0,2,1,4,3,0$ after that permutation. In the convention of `FiveIndex.present false`, the words are `10101` and `01010`, with true written as 1.
3. **One fixed set of centres.** Give every induced embedding of the nine-vertex figure in the amplified graph two fresh, independent centres. This includes the figure found for any future signing. Before merging, each sees one pentagon. At its hub and last vertex choose the sign opposite the closing edge and alternate along the remaining path. The two paths have indices $0,1,2,3,4$ and $0,5,6,7,8$. All rows extend simultaneously since no triangle uses two centres. After a merge the false centre sees the full figure and its mate becomes isolated. Every new neighbourhood is contained in an induced triangle-free figure, so every stage is four-clique-free.
4. **The obstruction.** If all centres have been merged, a signing restricts to a good signing of the amplified base. On its forced figure the full centre supplies a spoke assignment. Taking true edges on the nine indices gives exactly the graph and rim needed by 58's `DoubleFive.bad`, which rules out that assignment.
5. **The sender.** Finite induction gives a signable stage and a single next merge destroying signability. The two centres meet only at the hub. If the hub spokes agree, their rows combine. The finite lemma `inside` checks that every rim edge, in either direction, has both endpoints in a single pentagon. Inducedness excludes any further edge, so each triangle at the merged centre is covered by one original row. All other rows retain their constraints even when figures overlap. This contradicts the failing merge.

This supplies the adjacent sender needed for chaining. Separated signals, the three-root core and `Walk.Realised` belong to the subsequent construction.

## Pins and checks

| Input | Revision |
| --- | --- |
| Starting SHA and reference on `research/rr-60-synthesis` | `ec36dac83749dea747cebcba658966d24645b8a3` with no differences |
| [57, Core §1](https://github.com/Drefetr/open-math-agents/blob/ec96887dc651a428d7398f4a6a75483e5f1ecac2/RamseyRelative/Parallel/57-amplify/Core.md) | `ec96887dc651a428d7398f4a6a75483e5f1ecac2` for background |
| [58, Lean supplement](https://github.com/Drefetr/open-math-agents/tree/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit) | `d387151802181d2f64e2ba4bb207ea3619ef379e` via `HostData` and `HostPrice` |
| [70, Partite70](https://github.com/Drefetr/open-math-agents/blob/b04a3f7678a0f04d8a0deef312ff1a55879a50b0/RamseyRelative/Parallel/70-partite/Partite70.lean) | `b04a3f7678a0f04d8a0deef312ff1a55879a50b0` |
| [76, R6Contracts](https://github.com/Drefetr/open-math-agents/blob/44291322ce6f39f10d31a222cea50eaa291fb119/RamseyRelative/Parallel/76-assembly/R6Contracts.lean) | `44291322ce6f39f10d31a222cea50eaa291fb119` for the shared interface |
| Lean, Lake and leanchecker | 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` and its manifest |

58's separate unchanged `check-lean.sh` run rebuilt 35 modules, checked 28 axiom reports and passed fresh kernel replay. Its transcript matched the pinned `Lean.txt` byte for byte with SHA-256 `beba18d0cc7f25d056aefcac0fffe4c723c13297ca810aac1656497c46ee05bd`.

[replay.sh](replay.sh) extracts 58, 70 and 76 separately and builds the 34 modules through `HostPrice`, then `Partite70`, `R6Contracts`, `Negative71`, `NegativeContract71` and [Audit71](Audit71.lean) in a clean temporary directory. Warnings are errors. The audit checks all six public theorems, prints the types and verifies that each axiom report uses only `propext`, `Classical.choice` and `Quot.sound`. The script runs leanchecker individually on `Partite70`, `R6Contracts` and all three 71 modules and with `--fresh` on `Audit71` and its transitive imports. The [component transcript](Replay.txt) records the source hashes and these checks.

From the root of the 71 checkout, use Bash, Git, tar, GNU coreutils, Python 3 and the indicated Lean toolchain. With the pinned commits already fetched and mathlib prepared, only the final two commands are needed with the appropriate paths. Omit `--with-58` to skip the separate full 58 run.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/71-negative
a=d387151802181d2f64e2ba4bb207ea3619ef379e
p=b04a3f7678a0f04d8a0deef312ff1a55879a50b0
c=44291322ce6f39f10d31a222cea50eaa291fb119
git fetch --no-tags --depth=1 origin "$a" "$p" "$c"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/58" "$tmp/70"
git archive "$a:RamseyRelative/Parallel/58-audit" | tar -xf - -C "$tmp/58"
git archive "$p:RamseyRelative/Parallel/70-partite" | tar -xf - -C "$tmp/70"
math="$tmp/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$tmp/58"/*.lean "$tmp/70"/*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$d/replay.sh" "$math" --with-58 | tee "$tmp/run71.txt"
diff -u "$d/Replay.txt" "$tmp/run71.txt"
```
