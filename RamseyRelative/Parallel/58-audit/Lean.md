# Lean formalisation of the grouped cube construction

The entry point is [Audit58.lean](Audit58.lean). All names below are in `Price58`. The files use finite sets and a symmetric irreflexive adjacency relation. They import mathlib and each other. The separate enumeration for exact price eight contributes no premise.

## What is proved

Write $V(k)=\sum_{i=0}^k \binom{3k+1}{i}$. For **every** natural $h$ and **every** $k\ge 2^{32(2h+1)}$, `cube_transfer` proves $h<k$, $h<V(k)$ and the following two results.

* **Finite triangle-free sides, unconditional.** For each $m>V(k)+4$ there is a finite graph of exact independence cap $C=V(k)m$ admitting a fixed adjacent pair with no edits. Every triangle-free graph on the same old labels and three additional sites with independence cap at most $C$ differs on more than $h$ old unordered pairs. A specified star of precisely $V(k)$ erasures suffices, keeping the pair and adding the third site. This is `SideExists`, via [BareModel](BareModel.lean) and [ActualPrice](ActualPrice.lean). These examples use empty private layers and an empty core. They have no claimed adaptive provenance.
* **Three-root reduction.** There is a ranked grouped design $D$ on the $(3k+1)$-cube with $|S|=V(k)$. For every $m$, `Walk.Realised D m` implies `Walk.Achieved h (volume k) m`. The premise asks for one unsigned host with local construction data. The conclusion contains the full price and execution quantifiers. The transfer works for arbitrary ranked designs in [HostPrice](HostPrice.lean), theorem `Walk.Host.target`. The all-budgets implication `Walk.unbounded_host` takes a sufficient realization hypothesis for all the ranked cube designs. To use `cube_transfer` itself, realization just for its chosen designs suffices.

The **open Lean step** is to construct the value of [`Walk.Host`](HostData.lean) for positive budgets and sufficiently large $m$. In particular, there is no Lean existence proof here for the distant signal senders, their assembled core, or the private selectors and incidence tables. The [paper theorem](README.md) includes those steps. The checked bare examples cannot discharge this premise.

## The index theorem

1. [CubeBase](CubeBase.lean), [CubeConnect](CubeConnect.lean), [CubeDiameterUnion](CubeDiameterUnion.lean) and [CubeDiameter](CubeDiameter.lean) give the diameter theorem with equality. On a ground set of size $d\ge 2k+1$, diameter $\le 2k$ bounds the family by the volume of a radius-$k$ ball. Rigidity is asserted only at $d\ge 2k+2$. After down-compression, bounds on distance give bounds on pairwise unions by deleting intersections. The union induction improves the upper slice by shifts to a spare coordinate, decreasing the size of that slice whenever its union bound is too weak. Reversing down-compression uses connectivity of the disjointness graph on boundary $k$-sets.
2. [CubeGeometry](CubeGeometry.lean) identifies open neighbourhoods with balls about complementary centres. It proves symmetry, independence, equal sizes and the common-neighbour property for nonedges. [CubeSupport](CubeSupport.lean) gives `cube_support`, including the reverse direction at equality. Every maximum independent family is accounted for.
3. [CubeMajority](CubeMajority.lean) uses a counting proof. Put $u=2h+1$, $b=32u$. For each nonempty request at least one quarter of cell masks cover a strict majority. Pair a mask with its complement and break a tie by adding a fixed missing cell. The successful sets are increasing, so the Harris–Kleitman inequality gives at least $2^b/4^u$ good masks for at most $u$ requests. The sum of $2^{|A|}$ over all masks $A$ is $3^b$. Since $2^{32}2^{21}>4\cdot 3^{32}$, some good mask has fewer than $21u$ cells. Give each cell capacity $\lfloor3k/b\rfloor+1$. All such unions fit in $2k$ coordinates, and one completion per mask gives at most $2^b\le k$ centres. The theorem `Majority.exact_list` quantifies over requests **after** choosing the list.
4. [CubeHomes](CubeHomes.lean) and [CubeDesign](CubeDesign.lean) assign all $r=V(k)$ layers. A boundary centre gets a private omission set by choosing one difference per rival and filling to size $k$. Every support avoiding zero gets a home. The selected neighbourhoods each have exactly one layer, counting multiplicity. A strict majority lets us increase the centre weight by one for the through-zero avoidance assertion. The empty label is handled separately. See [PriceIndex](PriceIndex.lean) for the precise `Design` fields and `grouped_cube_at` for their construction.

## Grouped transfer and final graphs

[GroupBase](GroupBase.lean) quantifies over all independent site and old parts, including the empty site set. [ExtensionGraph](ExtensionGraph.lean) proves `Graph.extension_iff`, `Graph.affordable_iff` and `Graph.repair_iff`. They interpret the tests on actual graphs on the sum type. In particular the cost is the cardinality of the symmetric difference of unordered two-element edge sets, and every final graph has a row presentation.

The lower proof in [GroupLower](GroupLower.lean) obtains a single independent $(C-1)$-set missed by **every** candidate row simultaneously. A candidate is independent and hits every independent $C$-set of the same final old graph $K$, with $K$ triangle-free and of cap at most $C$.

* Tag each class point by its index and each private point by its layer home. Other tags may be arbitrary. The endpoints of all changes have at most $2h$ tags. Pick a support avoiding all these tags with exactly one active layer. Its classes and the whole layer are untouched.
* [GroupDamage](GroupDamage.lean) proves that once a link pair changes, at least one of its $h$ distinct centres keeps both legs. On an opposite pair insertion this gives a triangle. On a present pair erasure the corresponding triangle leaf gives $C+1$ independent points together with the classes. This argument concerns one changed pair at a time.
* The intact selector response forces each candidate to meet a class of the chosen support. A clean class point outside $S$ still sees $C$ neighbours by [GroupProfile](GroupProfile.lean), counting each prescribed cover separately. Its neighbours in $K$ are independent and would be missed by a row containing that point. Thus the contact lies in $S$ and excludes both $W$ and the zero class.
* Pick a through-zero support avoiding all nonzero damaged tags. Its classes and $W$ have size $C-1$. Pairs internal to the zero class and $W$, including cross pairs, have common-neighbour protection. Every other pair in this set has a clean endpoint. All candidates miss the set. Therefore any two distinct sites must be adjacent, even for identical rows. Three sites would form a triangle.

[OuterCap](OuterCap.lean) proves the large-trace bounds from repeated covers, local caps and size slack. [GroupPair](GroupPair.lean), [GroupChoice](GroupChoice.lean), [StarGraph](StarGraph.lean) and [StarTrace](StarTrace.lean) prove the upper construction. If a trace uses an erased edge, remove the star representatives and augment the remaining index set by zero. Otherwise charge the selected sites to distinct omissions on a support avoiding zero, or to the unit of slack and the centre omission on a support through zero. [SidePrice](SidePrice.lean) packages the bounds with common choices under equality of the class maps.

## What the unsigned construction must supply

The interface [HostData](HostData.lean) is on one graph $G$ with vertex type `U ⊕ Fin 3`. The right summand gives exactly the three roots. All of the following are properties of the unsigned graph or fixed auxiliary data. They involve no lower bound on edits or hypothesis on the outcome of the walk.

| Input | Checked consequence |
| --- | --- |
| An independent root set, all ambient marks confined to the core, the core $K_4$-free, a signing of the old triangles, the strict initial bare-degree surplus | The whole graph is $K_4$-free. Given forced links, each surviving root is live and all score minimizers are surviving roots. |
| Exact unsigned links on nine distinct labels each, a common reference, $h$ separated copies with their relative forcing property | [SenderCentre](SenderCentre.lean) flips just the rim edge and finds $h$ distinct opposite centres. [SignalLinks](SignalLinks.lean) gives the same inversion bit across roots. [Pentagons](Pentagons.lean) verifies the two signs, five unordered clauses each, inconsistency and every removal. |
| Unsigned switches, proper pattern sets with marker assignments, full choices for cone triangles and a private witness at each link triangle | [SelectorData](SelectorData.lean) and [LayerResponse](LayerResponse.lean) give the response after arbitrary core edits preserving the link. A nonroot conflict permits one swap. A root conflict switches to the full pattern with the chosen root marker omitted, so several assigned points may conflict at once. |
| Class and layer data of `Raw`, including contact covers, guards on the zero class and $W$, separation and size identities. Repeated class contacts, outer slack, and local safe bounds including roots | [HostCap](HostCap.lean) bounds every ambient safe set. Above cap its old part has at least $C-2$ points. Projection uses only bare class incidences, then charges roots in each active layer or the marker block. [Signing](Signing.lean) sends independent side sets to safe sets, giving attainment from the side proof. |

[RootWalk](RootWalk.lean) is a direct model of the two trials of [Trace19.route_suffix](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) on the local graph type. It includes a proof of minimal bad-subgraph existence, frozen ambient marking, both score comparisons, all ties, immediate stopping and an existence proof for runs. A failed first trial increments a separate counter. The second minimization is on the original labels of that turn. [Signing](Signing.lean) derives the one-root obstructions by restriction of a hypothetical signing to the surviving core. The theorem `Walk.Three.execution` gives three deletions and two failed probes. A theorem identifying the local types with the repository's `SimpleGraph` payment and accounting types is outside this development. There is no reliance on a converse to the repository's weaker route predicate.

The formal hand-off is to prove `Walk.Realised D m` on the grouped cubes. For the sender part it suffices to construct the unsigned copies and their sign constraints in [Signals](SignalLinks.lean). For the layer part the remaining targets are the static data of [SelectorData](SelectorData.lean), the private triangle leaves, and the two local safe bounds in [Host](HostData.lean). The outer construction must realize the incidence and repetition conditions with all these data on one graph. [Transfer §§1–2](Transfer.md) gives the paper construction. Neither the price theorem nor its formal reduction addresses unrestricted full-order comparison.

## Reproduction

The Lean work starts at [3128f82d9571637ff46daeb236dbcf63f2dfa157](https://github.com/Drefetr/open-math-agents/commit/3128f82d9571637ff46daeb236dbcf63f2dfa157) on `research/rr-58-audit`. Its parent is the unchanged synthesis [ef91ca12](https://github.com/Drefetr/open-math-agents/commit/ef91ca1297a9101534ebece183f110f9645d2282). Use Lean 4.33.1 with its matching Lake and leanchecker. The mathlib revision matches the [project pin](../../../Cap18Research/Lean134/lakefile.toml).

On Linux with Bash, Git, Python 3, GNU coreutils and the toolchain available, run from the repository root. Use a temporary checkout of mathlib. Lake resolves its dependencies from the checked-in manifest.

```bash
set -euo pipefail
src="$PWD/RamseyRelative/Parallel/58-audit"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth 1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$src"/*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$src/check-lean.sh" "$math" | tee "$work/run.txt"
diff -u "$src/Lean.txt" "$work/run.txt"
```

With an already prepared checkout only the final check and diff are needed. [check-lean.sh](check-lean.sh) compiles all 35 local modules in an empty temporary directory, checks the 28 named axiom reports and runs `leanchecker --fresh` on the entry point with its transitive imports. This is replay by Lean's kernel. The two-thread build treats warnings as errors. Limits are 180 seconds per local module and 900 seconds for fresh replay. A timeout or missing import gives no verification result. The transcript [Lean.txt](Lean.txt) includes the platform-specific version line. No solver, new axiom, native decision procedure, existing project build or checked-in binary artifact is used.

The recorded clean build and fresh replay took 5 min 59 s wall time here. A separate module-by-module replay also passed. All 35 local modules are reachable by imports from the entry point. The 28 reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`.
