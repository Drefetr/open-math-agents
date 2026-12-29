# 73 · Private triangle selector

[Leaves73.lean](Leaves73.lean) constructs the selector of [57, Core §2](https://github.com/Drefetr/open-math-agents/blob/ec96887dc651a428d7398f4a6a75483e5f1ecac2/RamseyRelative/Parallel/57-amplify/Core.md) with a comb. For every finite graph $Q$ on $X=M\oplus\mathrm{Fin}\,3$ with $q$ vertices and $\ell>0$ unordered triangles, the enlarged graph has **exact safe cap** $c=q+\ell-1$. Each triangle has a private independent witness of size $c-2$ with no contact to the triangle. The construction uses no signing, sender, cube, root independence or clique bound.

## Use from the switch layer

Import `Leaves73` and open `Price58.R6`. All label types have universe `Type`. Let `M` have `Fintype` and `DecidableEq` instances and let `Q : Price58.Graph (M ⊕ Fin 3)`. The following are the three entry points.

```lean
leavesOfListing (d : Leaves.Listing Q n) :
    LeafKit Q (Leaves.Point (M ⊕ Fin 3) n)

leafKit (Q : Price58.Graph (M ⊕ Fin 3)) (h : 0 < (Leaves.triangles Q).card) :
    LeafKit Q (LeafType Q)

hasLeafKit (Q : Price58.Graph (M ⊕ Fin 3))
    (h : ∃ x y z, Q.adj x y ∧ Q.adj x z ∧ Q.adj y z) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T), Nonempty (LeafKit Q T)
```

For example, a consumer with a rim can use the following pattern.

```lean
obtain ⟨T,fin,dec,⟨K⟩⟩ := hasLeafKit Q ⟨_,_,_,r.1,r.2.1,r.2.2⟩
have leaf := K.rimLeaf a x y r
```

Here `r : Price58.Walk.rim Q a x y`. For a fixed `K : LeafKit Q T`, use the same `Q`, private graph `K.H` and embedding `K.marker : (M ⊕ Fin 3) ↪ T` throughout. In `K.enlarged` the left summand is the core and the right summand is private. The only cross adjacency is equality to the core vertex's marker. `K.tf` and `K.markers` prove triangle freedom on the private part and independence of the markers. `K.bare`, `Leaves.core_centre` and `Leaves.core_marked` prove bareness at every private vertex, exclusion of new centres of core edges and preservation of marking.

| Need | Interface |
|---|---|
| Full private cover | `K.full_size`, `K.full_free`, `K.full_mark` give a private independent $c$-set containing every marker. |
| Local count | `K.cap S P` uses only `Leaves.Misses Q S` (no entire triangle in $S$), `K.H.Free P` and `∀ x ∈ S, K.marker x ∉ P`. `K.safe_cap` and `K.tight` give the exact ambient result. |
| Coordinates | `K.O : Finset ℕ`, `K.last`, `K.part : ℕ → Finset T`. The fields `last_mem`, `greatest`, `two`, `nonempty`, `apart`, `cover`, `singleton`, `final_part`, `free` establish the partition. `K.parts` gives its union, and `K.grouped` places any root marker at the last index. |
| Triangle | `K.D A` is a fixed function of the unordered set. `K.D_spec` and `K.triangleLeaf` give independence, exact marker membership, size and the cross exclusions. Restoring the three vertices gives $c+1$ points whose only edges are the triangle edges. |
| Rim | `K.rimWitness a x y` uses the same `K.D` on the cone triangle. `K.rimLeaf` omits its three markers and locates every private point in a coordinate. |

### Transport premises

* `K.embedded_cap` takes embeddings of $X$ and $T$ into a graph $G$. Every core edge must map to an edge, every private edge to a bare edge and every marker contact to a bare edge. For a `Walk.Safe G s` containing the two mapped selections it bounds their combined sizes by $c$. No other incidence hypothesis is used.
* `K.map_rim` and `K.map_triangle` take embeddings $f:M\hookrightarrow U$ and $g:T\hookrightarrow U$ with disjoint images. In the target graph on $U$, any edge between $g(u),g(v)$ must come from `K.H`, and any edge between $g(u),f(x)$ must have $u=K.\mathrm{marker}(\mathrm{inl}\ x)$. The first theorem takes `Walk.rim Q a x y` and restores only $f(x),f(y)$, giving size $c$, the root marker exclusion and the private clauses for `SelectorData.leaf`. The second takes the three edges in `Q.oldPart` and restores all three images, giving size $c+1$ and no edge touching the private part as in `Walk.Host.triangleLeaf`. Neither imposes an edge status on the restored images.

These are the selector contributions before extras and switch shores. Constructing the full switch layer and the outer host, establishing `Walk.Realised` and deriving price conclusions are outside this component.

## Proof

`Leaves.Listing Q n` lists all and only the unordered triangles injectively on `Fin (n+1)`. `Leaves.enumerate` constructs one from the triangle count. The private labels are markers, leaves and two copies of `Fin n`. At fork $i$ the left end sees leaf $i$, the right end sees every later leaf, and the ends see each other.

In a selection with leaves, every selected index except the greatest rules out both ends at its own fork. `Leaves.comb_count` counts those indices disjointly from occupied forks. For any chosen leaf, at least one of its three core vertices must be absent. All three markers are excluded by the leaf, so the absent vertex and its marker form an empty pair. This saves the one extra point from the leaf count. With no leaf the pair bounds alone suffice. The independent set of all markers and all left ends attains equality.

For a triangle $A$, `Leaves.index_spec` identifies its unique index $j$. The explicit `Leaves.witness d.A j` takes leaf $j$, the right end at $j$ if that fork exists, left ends elsewhere and all markers outside $A$. `Leaves.precise` verifies every membership rule. The abstract `K.D` chooses a witness satisfying the size, independence and marker conditions, so consumers need no choice of a specific compatible end. The case $n=0$ uses the empty pair type. [Audit73.lean](Audit73.lean) also instantiates this case directly.

The coordinate map uses a numbering of all private points, sending the three root markers to a new greatest value. Its image is the index set, which can have gaps. The leaf at zero supplies a second coordinate even when there is only one triangle.

## Provenance and replay

The refreshed `research/rr-60-synthesis` head was `ec36dac83749dea747cebcba658966d24645b8a3`, exactly the reference. The destination branch was absent on inspection. The initial interface commit is `c0a9e38454e3d580b2f6430feb1f3be2f78ff30f`. No `research/rr-76-assembly` contract or `research/rr-74-switches` source was available at the branch checks. The module imports only `HostPrice`. [Pins.json](Pins.json) records the later 58 supplement and toolchain. The old manifest predates that supplement.

On Linux use Bash, Git, Python 3, GNU coreutils, tar, Lean 4.33.1 and matching Lake and leanchecker. With the assigned branch checked out, run from the repository root. With a prepared checkout and the pinned 58 object already available, the short command is `bash RamseyRelative/Parallel/73-leaves/replay.sh /path/to/mathlib`. Otherwise the following sequence also repeats the separate 58 audit.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/73-leaves
git fetch --no-tags origin research/rr-58-audit
dep=d387151802181d2f64e2ba4bb207ea3619ef379e
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth 1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mkdir "$work/58"
git archive "$dep:RamseyRelative/Parallel/58-audit" | tar -xC "$work/58"
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$work/58/"*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$d/replay.sh" "$math" --audit58 | tee "$work/run73"
diff -u "$d/Replay.txt" "$work/run73"
```

The optional `--audit58` runs the unmodified 58 script on its own archive and compares the whole output with its `Lean.txt`. This check was run separately and matched byte for byte. The default [replay.sh](replay.sh) builds the 34 imports through `HostPrice` from source in a fresh temporary directory. It compiles both local modules with warnings as errors, checks 56 paired statements and axiom reports covering all 43 public theorems, replays both local modules individually and runs `leanchecker -v --fresh Audit73` with imports. [Replay.txt](Replay.txt) records the default run. The only reported axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. Version lines may differ on other platforms.
