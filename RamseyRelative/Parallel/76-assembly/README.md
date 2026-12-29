# Three-root hosts with unbounded edit price

[Assembly76.lean](Assembly76.lean) proves the following theorem without a construction hypothesis.

```lean
namespace Price58.R6
theorem unbounded_three_roots :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Walk.Achieved h r m
```

For each positive budget $h$, one star size $r>h$ works for all sufficiently large multiplicities $m$. The exact safe cap is $C=rm$. In fact `cube_three_roots` works for **every** $k\ge 2^{32(2h+1)}$ with

$$
r = \sum_{i=0}^k \binom{3k+1}{i}.
$$

Here $r$ is the cost of a particular successful repair. The guaranteed interval for the minimum cost is $[h+1,r]$.

## What is common to all runs and sides

The definitions below refer to 58 at [d3871518](https://github.com/Drefetr/open-math-agents/tree/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit). All vertex types are finite in `Type`. Graphs have symmetric irreflexive adjacency.

1. **One host per multiplicity.** [Walk.Achieved and Walk.Target](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/HostPrice.lean) give a type $U$ and a single $K_4$-free graph $G$ on $U\oplus\mathrm{Fin}\,3$. The roots are the three independent right labels. A safe set contains neither an ambient bare edge nor a triangle. Every safe set has size at most $C$, and one attains $C$. Both $G$ and its graph of all marks are unsignable. A signing exists on the old labels.
2. **The local walk.** In [RootWalk](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/RootWalk.lean) the initial marks are all edges in ambient triangles. On remaining labels $P$ only the endpoints of a mark have to survive. A live vertex is incident to an edge of an inclusion-minimal unsignable subgraph of these frozen marks. Write $B$ for bare degree into $P$ and $M$ for marked degree into the live set. First minimise $2(C-8-B)-(M-8)$ among live vertices, using integer arithmetic. If probing that deletion gives signability, erase the probed vertex. Otherwise record one failed probe and minimise the first score minus $2(M-8)$ on the original live set, then erase that minimiser. Stop at signability. A run exists, and every complete run from all labels, with all ties allowed, has three erasures, two failed probes and terminal set $U$. The failures do not consume deletions.
3. **Every terminal signing and both signs.** A [Signing](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/Signing.lean) is a symmetric Boolean function on old pairs splitting every old triangle. For each Boolean $b$, the side $H$ keeps all old bare edges and precisely the old ambient marks of colour $b$. This includes the marks whose only triangle centres were deleted. `Ten` identifies every marked root contact by its rim incidence. For each signing and sign a common inversion bit works at all three roots. Each actual rim comprises two pentagons sharing a hub on nine distinct labels, with five present and five absent unordered clauses. The spoke constraints are inconsistent. Deleting any one unordered clause removes both orientations and restores consistency.
4. **Common witnesses.** Before choosing the signing or sign, the theorem fixes an old centre $c$, a leaf set $L$ and three old-neighbour rows $R$. Every star edge from $c$ to $L$ is ambient bare. On every side, [Graph.ActualPrice](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/ActualPrice.lean) gives triangle freedom and exact independence number $C$. The first two rows with one edge between their new vertices give a triangle-free extension at cap $C$ with the old graph unchanged.
5. **Universal lower bound.** For every final graph $J$ on the same old labels plus three sites, triangle freedom and independence number at most $C$ imply $|E(H)\mathbin{\triangle}E(J[U])|>h$. All new rows and all site edges are free choices. The lower bound allows discarding the successful pair, insertions and erasures in any combination, and arbitrary intermediate graphs. Only the final symmetric difference of *unordered old pairs* counts. See [ExtensionGraph](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/ExtensionGraph.lean).
6. **Star upper bound.** Delete exactly $\{\{c,x\}:x\in L\}$, with $c\notin L$ and $|L|=r$. Keep the first two rows and their joining edge. The third site is isolated among the sites and has old row $\{c\}\cup L$. The result is triangle-free with independence number at most $C$. The final graph may depend on the side.

These are local `Price58.Walk` semantics. Connecting them to the repository's general recursion would require an equivalence proof. No claim is made about every minimum signing-deletion set, equality of the minimum price with $r$, or the unrestricted Ramsey comparison.

## Construction and interfaces

The [independent contract](R6Contracts.lean) was published first at [44291322](https://github.com/Drefetr/open-math-agents/commit/44291322ce6f39f10d31a222cea50eaa291fb119). It imports only `HostPrice`. [Interfaces.md](Interfaces.md) records the original division of work. The actual proof follows the same graph from the core to the final frame.

| Step | Checked construction |
|---|---|
| 70, 71, 72 | `amplify` supplies one symmetric palette per induced copy. `Negative.makeNegative` and `makeCore72` give the forced incident signals and the common three-root core, with $h$ copies per rim requirement. |
| 73, 74 | `leavesAdapter` preserves 73's marker embedding, private graph and cap. `spanning_layer` applies 74's `Switches.build` to those data. The local type is exactly the old core plus the private points. |
| 75 | `Outer75.Plan.frame` embeds every layer into the same unsigned graph, agreeing pointwise on the same core. The threshold is `p.threshold` in `OuterLayout75`. Repeated homes still get separate private layers. |
| 76 | [Transport76](Transport76.lean) pushes each sender subgraph forward separately. It extends the old signing and proves exact rim transport. Every triangle centre of a mapped edge is itself incident to a mark, so it lies in the image. This proves bareness in both directions, transports safe caps and permits the induced copies to carry the selector, assignments and triangle leaves. |
| 76, 58 | `Contracts.OuterFrame.host` constructs a host on **F.G itself**. `actual_frames` chooses the core and layer before any finite design or multiplicity. For every finite design of positive budget, `realise_design` gives eventual realisation. Ranking gives `Host.target` on that graph. `Walk.unbounded_host` supplies and discharges the design quantifiers. |

The assembly uses only `Outer75` from 75. [Audit76](Audit76.lean) additionally checks 75's independent `Realise75` route. The proof of `unbounded_three_roots` does not call that endpoint.

### Conditional lemmas

The full types are in [R6Contracts](R6Contracts.lean). `from_constructors` takes the following six propositions in order. `three_constructors` discharges the first, second and fourth. The final proof directly builds the frames it uses.

The separate lemma `chosen_constructors` only asks for a construction from a selector on `core72 h pos`. For each $h>0$, each finite decidable $T$ and each `Price58.R6.LeafKit (core72 h pos).Q T`, it requires one layer $L$ on that core such that every ranked cube design with $k>h$ eventually has an `OuterFrame D L m`. The audit applies this lemma to `chosen75` at [720308a3](https://github.com/Drefetr/open-math-agents/commit/720308a38a926441cb9fcb2eb705820dd42116a5) to give `via_chosen75` with no premises.

| Proposition | Input and output |
|---|---|
| `FibreAmplification` | Every properly five-labelled finite four-clique-free graph admits the finite induced amplification for every symmetric Boolean colouring. |
| `MakeNegative` | `FibreAmplification → Nonempty NegativeSender` |
| `MakeCore` | `NegativeSender → ∀ h, 0 < h → Nonempty (CoreKit h)` |
| `MakeLeaves` | For any `C : CoreKit h`, some finite decidable type `T` carries `Contracts.LeafKit C T`. |
| `MakeLayer` | For any such `C,T`, `Contracts.LeafKit C T → Nonempty (Contracts.LayerKit C)`. |
| `MakeOuter` | For positive $h$, $k>h$, any ranked cube design of parameter $k$ and any `C,L` at $h$, eventually every $m$ admits `OuterFrame D L m`. |

The last sufficient interface requests inducedness on **all** local labels, even if the type has unused labels. The proof uses 74's spanning layer and supplies its exhaustion proof to 75. There is no assertion of `MakeOuter` for arbitrary padded local types and no residual hypothesis in the final theorem.

## Reproduction

The starting SHA of `research/rr-60-synthesis` is `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the reference. There was no existing assembly branch. The [pin manifest](Pins.json) records full SHAs, ordered single-parent histories, directory tree IDs and complete lists of added paths. For 57 and 58 the history starts at the previous synthesis. Every Round 6 provider starts at the source above. The 58 pin includes the later Lean supplement.

Run from a checkout of `research/rr-76-assembly` in the fork, with Python 3.12, Git, Bash, GNU coreutils and Lean 4.33.1. The commands below share one Bash session. The example assumes a clean mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. Set `MATHLIB` to its absolute path. A full clone already containing the pin histories can skip the fetch.

```bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
src=RamseyRelative/Parallel/76-assembly
refs=()
for branch in 57-amplify 58-audit 70-partite 71-negative 72-core 73-leaves 74-switches 75-outer; do
  refs+=("refs/heads/research/rr-$branch:refs/remotes/origin/research/rr-$branch")
done
git fetch --no-tags origin "${refs[@]}"
python3 -B "$src/replay.py" --plan
```

If the checkout is shallow, fetch enough history to include the recorded bases and every intermediate parent. To prepare a new mathlib cache, collect just the explicit mathlib imports from the pins and this directory.

```bash
mapfile -t imports < <(
  {
    awk '/^import Mathlib\./ {print $2}' "$src"/*.lean
    python3 -B - "$src/Pins.json" <<'PY'
import json, subprocess, sys
for name, info in json.load(open(sys.argv[1]))["sources"].items():
    for f in info["additions"]:
        if f.endswith(".lean"):
            ref = info["head"] + ":RamseyRelative/Parallel/" + name + "/" + f
            for line in subprocess.check_output(["git","show",ref], text=True).splitlines():
                if line.startswith("import Mathlib."):
                    print(line.split()[1])
PY
  } | sort -u
)
(cd "$MATHLIB" && lake exe cache get "${imports[@]}")
python3 -B "$src/replay.py" "$MATHLIB"
```

[The script](replay.py) regenerates the manifest from the pinned objects and rejects mismatches, unexpected parent chains or out-of-directory changes. It archives each dependency separately. The first pass runs 58's original `check-lean.sh` with its original file list. The integration pass uses another empty directory with Lean sources only, clears inherited Lean paths, orders the imports and treats warnings as errors. It checks all public declarations of 76 against paired `#check` and `#print axioms` commands, runs `leanchecker -v` on every 76 module, then runs `leanchecker -v --fresh Audit76` with imports.

For a later second pass, refresh the same refs and write the candidate manifest outside the checkout. The published pins stay unchanged. This reuses the separate verification of unchanged 58 and recompiles all integration dependencies.

```bash
git fetch --no-tags origin "${refs[@]}"
candidate=$(mktemp)
python3 -B "$src/replay.py" --snapshot > "$candidate"
python3 -B "$src/replay.py" --pins "$candidate" --integration-only "$MATHLIB"
```

## Verification record

[Replay.txt](Replay.txt) contains two runs, first 58's original check in its own directory and then the integration command with `--integration-only`. The first output matches 58's `Lean.txt` byte for byte. It covers 35 source modules and 28 axiom reports. The second build starts from the archived sources listed at the top of its log. It compiles 69 modules and replays the five local modules individually. Across the two 76 audit files, 45 public declarations and 10 imported results have paired checks and axiom reports. Fresh kernel replay of `Audit76` includes the transitive imports.

The endpoint's complete axiom report is

```text
'Price58.R6.unbounded_three_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The sources were integrated in disposable directories. No branch was merged and no prebuilt project objects, enumeration results or numerical certificates were used. The primary proof is in `Assembly76`. The later 75 pin adds the independent adapter used by the audit.
