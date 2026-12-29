# 74 · Switches and private covers

[Switches74.lean](Switches74.lean) proves **`Price58.R6.makeLayer : Price58.R6.Contracts.MakeLayer`**. The construction uses the supplied selector on the same core. It produces one finite layer, its induced extension, all unsigned selector data, triangle witnesses, a tight safe cap and a strict root surplus. The private graph and its size are fixed before choosing the number of copies or the class parameter $m$.

## Handoff to 75 and 76

Import `Switches74`. The names below are in `Price58.R6`. The shared interface is [R6Contracts.lean at 44291322](https://github.com/Drefetr/open-math-agents/blob/44291322ce6f39f10d31a222cea50eaa291fb119/RamseyRelative/Parallel/76-assembly/R6Contracts.lean). The later transport commit `c35eda612a1acef1d472f8ab45da75b3739ac8c3` leaves that file unchanged.

```lean
example : Contracts.MakeLayer := makeLayer

example (outer : Contracts.MakeOuter) (h : ℕ) (pos : 0 < h) (k : ℕ) (hk : h < k)
    (D : Design (Finset (Fin (3*k+1))) h) (cube : IsCube k D) (rank : Ranked D)
    (C : Contracts.CoreKit h) :
    ∃ L : Contracts.LayerKit C, ∃ m₀, ∀ m ≥ m₀, Nonempty (Contracts.OuterFrame D L m) := by
  obtain ⟨L⟩ := layerForCore C
  exact ⟨L,outer h pos k hk D cube rank C L⟩
```

This example was checked in a temporary overlay importing `Transport76`. When both interfaces are in scope, use `Contracts.LayerKit C` for the shared contract and `Price58.R6.LayerKit Q Y` for the local graph interface. In `namespace Price58.R6`, unqualified `LayerKit` refers to the local record even after `open Contracts`. The example's `k` is the cube parameter. The common private cap used by 75 is `L.k`. There is no import of `Assembly76`.

| Entry | Premises and result |
|---|---|
| `layerKit K` | For any finite $M,T$ with decidable equality, $Q$ on $M\oplus\mathrm{Fin}\,3$ and `K : LeafKit Q T` from 73, returns `LayerKit Q (Switches.Y (Switches.Input.ofLeaves K))`. |
| `hasLayerKit Q tri` | Given only three pairwise adjacent vertices of $Q$, obtains a finite $Y$ with decidable equality and `Nonempty (LayerKit Q Y)` by constructing the selector with 73. |
| `makeLayer` | For every `{h} (C : Contracts.CoreKit h) {T : Type} [Fintype T] [DecidableEq T]`, maps `Contracts.LeafKit C T` to `Nonempty (Contracts.LayerKit C)`. It takes the smaller contract input directly. |
| `layerForCore C` | For every `{h} (C : Contracts.CoreKit h)`, proves `Nonempty (Contracts.LayerKit C)`. The selector comes from `C.triangle`. Neither positivity of $h$ nor a cube is needed here. |

[SwitchInput74](SwitchInput74.lean) retains the graph, markers, cap, witnesses and partition supplied by either selector. For the direct 73 path, the witness is exactly `K.D A` with `K.D_spec`. The smaller contract interface specifies a cap but omits its numerical formula. The construction uses that cap throughout. Independence of the markers follows from membership in the full independent set. Only the final specialization [SwitchContract74](SwitchContract74.lean) uses the core signals to relate actual rim and link edges. It takes `U = C.M ⊕ Y`, includes the old core on the left and uses every private point on the right. Moving the roots to the final summand merely reorders the labels of `L.enlarged`.

## Construction and proofs

Write $X=M\oplus\mathrm{Fin}\,3$, $q=|X|$ and $D$ for the selector on $T$. Let $c_D$ be its cap. For 73, $c_D=q+\ell-1$ where $\ell$ counts unordered core triangles. [SwitchBase74](SwitchBase74.lean) sets
$$
 b=|T|+15q+11,\quad c=b|O|+c_D,\qquad k=c+|O|l .
$$
Here $l$ is one greater than the total nonswitch order including $X$. `layer_parameters` checks the requested strict padding inequality and the exact formulas for 73. All labels are finite sum, product, subtype and dependent sum types. No search certificate is used.

* **Patterns.** `pick` maximizes cardinality over the independent subsets of $D_P=\bigcup_{i\in P}D_i$ by a finite powerset maximum. For each proper $P$, the $Z_P$ labels comprise one reserved copy of $X$ and an initial segment of surplus labels. `fiber_size` proves the subtraction has enough room and `points_size` gives $|Z_P|=c-b|P|-\alpha(D[D_P])$. Surplus label $j$ is assigned to root $j\bmod 3$. The first omission is the minimum of $O\setminus P$.
* **Edges.** A pattern point sees its assignment, the first omitted group except its own marker, and the shore opposite each membership bit. Each group consists of the original part and $b$ independent extras and sees shore zero. A switch is complete bipartite. [SwitchBare74](SwitchBare74.lean) excludes private triangles using part independence and the opposite shores at the first omission. A private vertex has at most one core neighbour. Two private neighbours of one core point are independent by the marker exception. Thus every edge meeting the private part is bare locally.
* **Cap and surplus.** [SwitchCap74](SwitchCap74.lean) counts an occupied shore at most once per coordinate. An empty switch saves at least $l$. Otherwise the chosen shores force a unique bit pattern. At the full pattern use the input selector cap. At a proper pattern only $Z_P$ and groups in $P$ survive. Match each selected core vertex to its distinct, missing reserved point in $Z_P$. Each nonroot has one marker and one reserved contact per pattern. In the empty pattern alone, each root has at least $4(q-1)+1$ additional contacts, by injecting $i$ at surplus index $3i+a$. This proves the strict `Contracts.LayerKit.surplus` inequality inside the layer itself.
* **Covers.** [SwitchCovers74](SwitchCovers74.lean) takes full chosen shores in every case. The full cover uses all extras and the input full set. Proper covers use the available extras, `pick` and every point of $Z_P$. A singleton pattern includes its entire independent part because that part already attains the maximum. Singletons are proper since $|O|\ge2$. The empty pattern covers each zero-shore, the full pattern all one-shores and extras, and each $Z_P$ its own points. Every cover meets a neighbour of every core vertex. `LayerKit.tight y` gives attainment through any prescribed private vertex.
* **Selector and witnesses.** [SwitchSelector74](SwitchSelector74.lean) constructs `ProperPattern` at every proper pattern, including `avoids`, `shape`, `once` and `core_edges`. Distinctness is used only on the actual assigned labels. Total maps may repeat the default root or its marker elsewhere. At each triangle the full shores, extras and private witness give $k-2$ independent points avoiding all three vertices. Restoring two rim endpoints gives size $k$ with the root marker omitted. Restoring three old vertices gives size $k+1$ with no edge meeting the private selection. The edited response remains the theorem of 58.

## Use inside a larger graph

[LayerKit74](LayerKit74.lean) and [SwitchMap74](SwitchMap74.lean) separate the two kinds of transport.

| Claim | Required information |
|---|---|
| Private covers, proper patterns, triangle noncontacts and sizes | Disjoint embeddings of the old core and the private points, with adjacency preserved and reflected on private pairs and private-to-old-core pairs, suffice. Cover independence alone needs only reflection on private pairs. Pairs within the old core may change. |
| `L.selector` | Additionally every source rim edge must map to a target link edge, and each target rim edge must lift to a source rim edge with that root. The target link may be larger. |
| `L.triangleLeaf` | The three specified old vertices form a triangle in the original core. The target edges among them are unrestricted. |
| `L.embedded_cap` | Core edges must survive. Every private edge and every contact, including contacts with roots, must be bare **in the ambient graph**. Both mapped selections must lie in the same ambient safe set. The theorem bounds the sum of their sizes. |
| Bare counts and confinement of marking | An induced copy preserves its internal edges. External common neighbours could mark formerly bare edges. The outer graph must exclude new triangle centres on these edges before using ambient bareness or the local degree comparison. |

[Downstream check](Integration.md) records an independent test with 75's concrete outer graph and 76's assembly. The host conclusion uses those separate constructions. The layer alone supplies no exact edit price, minimum-deletion variant or unrestricted Ramsey comparison.

## Provenance and replay

The refreshed `research/rr-60-synthesis` head was `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the reference. The destination was absent. [Pins.json](Pins.json) fixes the paper construction of 57, the later Lean supplement of 58, Leaves73, R6Contracts, Lean 4.33.1 and mathlib. The Lean sources and replay script are at [6eb63f94](https://github.com/Drefetr/open-math-agents/commit/6eb63f94daef43aeeb1c484201b53b30f102edc8). The old synthesis manifest predates the 58 supplement.

With matching Lean, Lake and leanchecker on PATH, a prepared pinned mathlib checkout and the three input Git objects available, run `bash RamseyRelative/Parallel/74-switches/replay.sh /path/to/mathlib` from the repository root. The following Linux sequence prepares mathlib and includes the separate 58 audit. It needs Bash, Git, tar, GNU coreutils, Python 3 and network access for the dependencies.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/74-switches
git fetch --no-tags origin research/rr-58-audit research/rr-73-leaves research/rr-76-assembly
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth 1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mkdir "$work/58"
git archive d387151802181d2f64e2ba4bb207ea3619ef379e:RamseyRelative/Parallel/58-audit |
  tar -xC "$work/58"
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$work/58/"*.lean "$d/"*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$d/replay.sh" "$math" --audit58 | tee "$work/run74"
diff -u "$d/Replay.txt" "$work/run74"
```

[replay.sh](replay.sh) checks the three Git objects, uses 58's own directory exclusively for that audit, and compiles the 34 modules through HostPrice, Leaves73, R6Contracts and all 11 local modules in a separate empty directory. Warnings are errors. [Audit74](Audit74.lean) pairs `#check` and `#print axioms` for all 45 public theorems and 13 additional definitions. The script checks completeness and the axiom list, then runs individual kernel replays and `leanchecker -v --fresh Audit74` with imports. [Replay.txt](Replay.txt) records the clean run. The version line is platform dependent.

The independent unmodified `check-lean.sh` run matched 58's `Lean.txt` byte for byte. All 58 local axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. No binary artifact is included.
