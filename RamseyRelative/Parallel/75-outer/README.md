# 75 · An unsigned host for every finite design

**The realisation and unbounded-price theorems have no remaining construction premise.** Import [Realise75](Realise75.lean) for the specialisation to 70–74. Import [Outer75](Outer75.lean) for the constructor on supplied kits. Names below are in `Price58.R6`. The vertex types are in `Type`. Use `[DecidableEq V] [Fintype V]` for a design on $V$.

| Entry point | Inputs and result |
|---|---|
| `Outer75.Plan.host` | Given `p = ⟨D,C,L⟩`, $m\ge p.\mathrm{threshold}$ and $h>0$, returns `Walk.Host p.D (p.G m hm) (p.D.S.card * m)`. Its internal `m` is exactly the supplied $m$. |
| `outer75` | Given $h>0$, `D : Design V h`, `C : Contracts.CoreKit h` and `L : Contracts.LayerKit C`, gives $\exists m_0,\ \forall m\ge m_0,\ \mathrm{Walk.Realised}\ D\ m$. |
| `target75` | The same inputs plus `Ranked D` give eventual `Walk.Achieved h D.S.card m`. |
| `unbounded75` | Assumes exactly `∀ h : ℕ, 0 < h → ∃ C : Contracts.CoreKit h, Nonempty (Contracts.LayerKit C)` and gives the all-budget conclusion below. |
| `realise75` | Only $h>0$ and `D : Design V h`. Supplies eventual realisation for **every** such finite design. |
| `achieved75` | Adds `Ranked D` to `realise75` and supplies eventual achievement at $r=\lvert D.S\rvert$. |
| `unbounded_price75` | Uses `Walk.unbounded_host` with `realise75`. The only argument after $h$ is a proof of $0<h$. |

```lean
theorem unbounded_price75 : ∀ h : ℕ, 0 < h →
    ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Price58.Walk.Achieved h r m
```

Here [Achieved and Target](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/HostPrice.lean) quantify over one finite $K_4$-free graph of exact safe cap $rm$ for each $m$. The full host and its frozen marked graph both fail signability. A run exists. All runs in the two-trial `Walk` model delete exactly the three independent roots, with two failed probes. The old graph admits a signing, and the ten clauses have the common orientation and minimality guarantees of `Walk.Ten`. A single choice of star centre, leaves and rows precedes the universal quantifiers over terminal signings and sides. The first two rows give an adjacent pair without edits. Every triangle-free triple preserving the cap costs more than $h$ final old unordered pair changes. Exactly $r$ specified star erasures suffice, retaining the pair. See [ActualPrice](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/ActualPrice.lean).

This leaves the minimum price within that interval unspecified. There is no claim about arbitrary minimum signing-deletion sets, an identification of `Walk` with the repository's `SimpleGraph` recursion, or the unrestricted Ramsey comparison.

## Construction and sufficient threshold

Write $d=|C.M|$, $q=d+3$, $r=|D.S|$, $y=|L.Y|$, $a=|L.U|$ and $k=L.k$. The letter $k$ here denotes the private cap. The construction fixes the following sizes before choosing $m$.

$$
 b=d+ry+4+3q+1+a,\qquad w=q+3b,\qquad e=d+w+ry.
$$

[OuterLayout75](OuterLayout75.lean) uses $M\sqcup W\sqcup(S\times Y)\sqcup\mathrm{Point}$ for the old type and adds `Fin 3` externally. It matches all $q$ core vertices to distinct markers, then gives each root $b$ additional markers. The extra $a$ places allow a total injection on the local carrier even if it has unused labels. The nonroot upper bound is $d+ry+4$, allowing the entire core, every private vertex and one marker. The new markers alone give each root more than that bound plus $3(q-1)$. The private surplus field of the shared interface is used only to obtain a padding label in a nonempty $Y$.

A uniform sufficient threshold, with no optimality assertion, is

$$
 m_0=(w+1+rk)+(e+r+5+y(e+3)).
$$

Class zero has $m-w-1$ points. Every other class $j$ has $m-k|\{i\in S:\mathrm{home}(i)=j\}|$ points. `room` proves that each debit can be paid and each class has at least $h$ points and at least $y(e+3)$ points. In every class an injection reserves one position for each pair in $Y\times\mathrm{Fin}(e+3)$. For a position labelled by $v$, every copy with adjacent home uses the independent $k$-cover through $v$. A fixed private label handles unused positions. Distinct copies have no private edges between them, so this simultaneous choice works even when several homes coincide.

[OuterGraph75](OuterGraph75.lean) defines all edges in `Plan.E`. The class joins are exactly the index edges. Markers see their owner and all classes in $S$. Class points have no core neighbours. Two adjacent classes cannot see a common private point because its home would give an index triangle. They cannot both see a marker because $S=N(0)$ is independent. Two private neighbours of one class point are either in different copies or in one independent cover. For triangles disjoint from the classes, a marker has only one possible core neighbour. A triangle meeting a private point would already mark that point in its local graph, contrary to `L.only` and selector separation. This proves ambient confinement before any deletions.

## Field ledger

The [Raw](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/GroupProfile.lean) constructor is [Plan.raw](OuterRaw75.lean). The [Host](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/HostData.lean) constructor is [Plan.host](Outer75.lean). All fields below use the same `Plan.G`.

| Fields | Witness or proof |
|---|---|
| `H`, `ambient` | `G.oldPart`, by definition. |
| `cls`, `layer`, `M`, `W` | Images of the injections `slot` followed by `point`, `put`, `f` and `mark`. Inactive layers are empty. |
| `tag`, `cls_tag`, `layer_tag` | Class index on points, home on private points and zero elsewhere. `cls_mem` and `layer_mem` recover the tags. |
| `k`, `m`, `capacity` | `L.k`, supplied $m$, and $rm$ by definition. |
| `link` | `imageLink (p.f m) p.C.link`, using the common nonroot injection. |
| `layer_apart`, `cls_apart`, `cls_W`, `off` | Different copy indices and disjoint sum constructors. |
| `cls_size`, `zero_size` | `cls_card`, `debit` and `room` give exact natural-number subtractions. |
| `cls_edges`, `sees_W` | The class and marker clauses of `E`. |
| `prescribed` | `chosen_card` transports a local cover through the subtype and private injection. |
| `a_free`, `a_cross`, `b_free` | `D.independent` excludes class joins and represented homes. `D.b_disj` excludes marker contacts on a through-zero support. |
| `guards` | The zero class together with $W$ is independent. Any one class indexed by $S$ supplies at least $h$ common neighbours to every pair there. |
| `positive`, `free`, `four` | Supplied positivity, `induced`, `liftFree75` and `liftFour75` on the core. |
| `only` | `point_no`, `marker_no` and `private_no` in the full graph. `classBare` also gives ambient bareness directly. |
| `surplus` | `marker_bare` and [surplus75](OuterMarkers75.lean) use the upper and lower degree bounds above. |
| `start`, `signals` | [OuterSignals75](OuterSignals75.lean) extends the signing, transports each sender subgraph and pulls arbitrary colourings back. `rim75` excludes new rim pairs. |
| `privateLayer` | [OuterCopies75](OuterCopies75.lean) and [transportSelector75](OuterSelector75.lean) transport the proper patterns, assignments, markers and leaves along `copy`. |
| `triangleLeaf` | [liftTriangle75](OuterCapMap75.lean) uses `only` to place any common neighbour of an embedded link in the old core. The local witness maps with its cardinality unchanged. |
| `extra`, `slack`, `cover`, `parts` | `fixed` embeds the $e$ nonclass points. Case analysis recovers exactly the required parts. The threshold gives $e+r+4<m$. |
| `repeatCover` | `pick_slot` gives $e+3$ distinct neighbours in each required class for each private point. |
| `oneCap` | [liftCap75](OuterCapMap75.lean) pulls back an ambient safe set. Any ambient triangle witness for a local bare edge would lie in the embedded core, contradicting local bareness. |
| `markerCap` | [markerCap75](OuterMarkers75.lean) applies `Walk.marker_safe` to the bare matching including all three roots. |

## Integration with 76

`Plan.copy_induced` preserves adjacency on the local core, private subset and roots. The kit permits other labels. `Plan.copy` sends these injectively to spare marker positions, and the direct host construction never needs their adjacencies. `Plan.frame` has the additional premise `∀ x : L.U, x ∈ univ.map L.e ∪ L.Y` because `Contracts.OuterFrame.copies` requests inducedness on the entire local carrier. The standalone theorem `outer75` has no such premise.

`fullLayer75` proves exhaustion for a layer built by 73–74 on any supplied core. `frame75` fixes one such layer before quantifying over all finite designs and sufficiently large $m$. `chosen75` consumes the particular `LeafKit` on `core72 h pos` and uses that selector in `layerKit`. It supplies exactly the argument of `chosen_constructors` in [76 at d5d70750](https://github.com/Drefetr/open-math-agents/blob/d5d707508a4b63e21c0ccd3d10a39c6b01181456/RamseyRelative/Parallel/76-assembly/Assembly76.lean). This covers the selected layer required by the assembly. We do not claim `Contracts.MakeOuter` for arbitrary unused local labels.

A separate consumer check with the two compiled modules accepted `#check Price58.R6.chosen_constructors Price58.R6.chosen75`. Compile the pinned assembly separately before importing the two modules together. Inserting the switch imports into that version of the assembly source makes unqualified `LayerKit` resolve to `Price58.R6.LayerKit` where the code expects `Contracts.LayerKit`. No module here imports `Assembly76`.

## Provenance and replay

The refreshed source `research/rr-60-synthesis` was `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the reference. The target branch `research/rr-75-outer` was absent. Work started in an isolated checkout. [Pins.json](Pins.json) lists commit and directory tree IDs, import order, compiler and mathlib. The 58 supplement at `d387151802181d2f64e2ba4bb207ea3619ef379e` replaces the earlier paper-only manifest entry. The shared contract is the `44291322ce6f39f10d31a222cea50eaa291fb119` version. The only import from 76 is `R6Contracts`. The independent specialisation imports `Core72` and `Switches74` in a separate module.

Use Linux with Bash, Git, tar, Python 3, GNU coreutils, Lean 4.33.1 and its matching Lake and leanchecker. From the fork root with the pinned objects available, prepare a clean mathlib checkout. The following commands use a fresh temporary directory. If mathlib is already prepared, use just the last two commands with the appropriate `math` and `work` paths.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/75-outer
work=$(mktemp -d)
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout -q --detach FETCH_HEAD
git archive d387151802181d2f64e2ba4bb207ea3619ef379e:RamseyRelative/Parallel/58-audit |
  tar -xf - -C "$work" --wildcards '*.lean'
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$work"/*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}" Mathlib.Combinatorics.HalesJewett \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Sigma)
bash "$d/replay.sh" "$math" --with-58 | tee "$work/Replay.txt"
diff -u "$d/Replay.txt" "$work/Replay.txt"
```

[replay.sh](replay.sh) validates the pins, builds the imported sources and every local module in a clean temporary directory, treats warnings as errors, verifies the audit list and checks the axiom reports. It runs `leanchecker -v` on all eleven local modules and `leanchecker -v --fresh Audit75` with imports. The optional `--with-58` also runs the original 58 replay on its own uncontaminated archive and compares it byte for byte with `Lean.txt`. That comparison was run separately here. No checked-in project binaries enter either build. A missing pin, failed build or timeout gives no verification result.

### Verified run

[Replay.txt](Replay.txt) records the clean 65-module build, 53 axiom reports including all 43 public theorems, all eleven individual replays and successful fresh replay of [Audit75](Audit75.lean) with its imports. The reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The local build used the pinned mathlib cache and compiled the missing `Mathlib.Data.Fintype.Sigma` from that same revision. The independent 58 run matched its 28-report transcript exactly, with SHA-256 `beba18d0cc7f25d056aefcac0fffe4c723c13297ca810aac1656497c46ee05bd`.
