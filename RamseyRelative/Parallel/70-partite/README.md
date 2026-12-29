# Partite amplification on five labels

[Partite70.lean](Partite70.lean) proves the finite amplification step for the sender construction. In `Price58.R6`, `amplify_pair` handles one specified pair of distinct labels, in either orientation. `amplify` handles all ten pairs at once. Both apply to disconnected graphs, empty fibres and missing pairs.

The input is a finite `Price58.Graph` with decidable vertex equality, no four-clique and a proper labelling into `Fin 5`. The amplified graph and its proper labelling are fixed before the symmetric Boolean colouring. The induced embedding and symmetric palette can depend on that colouring. There is no assumption about monochromatic triangles, a Ramsey seed, or the clique number of the target of the labelling.

## Interface for 71 and 76

The source-only commit [6250e671](https://github.com/Drefetr/open-math-agents/commit/6250e67120049b7313ed64edfd221a4fb73d180b) supplies `Partite70` and its audit. The following example was compiled separately and gives the full witness for the requested `FibreAmplification` property. The shared name in `Price58.R6` is reserved for the assembly interface. Neither `research/rr-76-assembly` nor `research/rr-71-negative` was available at the integration check, so there is no dependency on either branch.

```lean
import Partite70
open Finset Price58

example {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (f : U → Fin 5)
    (h4 : Walk.FourFreeOn G univ) (hf : ∀ x y, G.adj x y → f x ≠ f y) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Graph V) (g : V → Fin 5),
      Walk.FourFreeOn H univ ∧ (∀ x y, H.adj x y → g x ≠ g y) ∧
      ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
        ∃ e : U → V, Function.Injective e ∧ (∀ x, g (e x) = f x) ∧
          (∀ x y, H.adj (e x) (e y) ↔ G.adj x y) ∧
          ∃ d : Fin 5 → Fin 5 → Bool, (∀ a b, d a b = d b a) ∧
            ∀ x y, G.adj x y → c (e x) (e y) = d (f x) (f y) :=
  Price58.R6.amplify G f h4 hf
```

In particular, apply the witness once to the whole base, then obtain one embedding for the given colouring. All components use the same palette. Values on missing label pairs and the diagonal have no edge constraints.
For an edge-only colouring `c : ∀ x y, H.adj x y → Bool`, use `fun x y => if h : H.adj x y then c x y h else false`. This extension is symmetric. The embedding's adjacency equivalence removes the added cases, and the palette's symmetry gives equal colours for any two edges with the same unordered label pair. A separate temporary Lean example checked this conversion.

Constructing the base, identifying centres, building senders and realising the three-root host remain separate steps.

## Proof

1. For labels $a\ne b$, use the identity when there is no oriented edge from $a$ to $b$. Otherwise take those oriented edges as the alphabet. Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension` fixes a finite coordinate type. Lines inject into words of optional letters by `Line.idxFun`, even for a singleton alphabet.
2. Each of the two fibres consists of all words in vertices of that label. Their adjacency test is coordinatewise. Outside the pair use one private copy of every vertex for each line. Any edge touching a private vertex must be the image of an original edge in that particular copy.
3. At fixed coordinates put the appropriate endpoint of the specified letter. At variable coordinates keep the original vertex. Reading a variable coordinate recovers the original vertex and reflects adjacency on the two fibres. The private line tag and injectivity give reflection for every other pair. This proves inducedness, including nonedges.
4. Among any three pairwise adjacent vertices at least one is private, since the two shared fibres are bipartite. All neighbours of that vertex belong to its copy. A four-clique would therefore pull back to the original graph.
5. `wordEdge` certifies that every word in letters gives an actual edge of the power. Its colour defines the Hales–Jewett colouring. On a monochromatic line its two endpoints agree with the images in the associated copy. Symmetry treats the reverse orientation.
6. Induct over a finite set of pairs with first label smaller than second. Pull back through the last embedding and compose the two induced embeddings. Finally evaluate the palette on the minimum and maximum labels. Properness ensures that every edge uses one of the strict pairs.

## Pins and replay

| Input | Revision |
| --- | --- |
| Source and reference, `research/rr-60-synthesis` | `ec36dac83749dea747cebcba658966d24645b8a3`, unchanged |
| [57, Core §1](https://github.com/Drefetr/open-math-agents/blob/ec96887dc651a428d7398f4a6a75483e5f1ecac2/RamseyRelative/Parallel/57-amplify/Core.md) | `ec96887dc651a428d7398f4a6a75483e5f1ecac2`, background only |
| [58, Lean supplement](https://github.com/Drefetr/open-math-agents/tree/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit) | `d387151802181d2f64e2ba4bb207ea3619ef379e`, imported through `HostData` |
| Lean, Lake and leanchecker | 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474`, dependencies from its manifest |

The separate run of 58's unchanged `check-lean.sh` rebuilt all 35 modules, checked its 28 axiom reports and passed fresh kernel replay. Its output matched the [pinned transcript](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/Lean.txt) byte for byte (SHA-256 `beba18d0cc7f25d056aefcac0fffe4c723c13297ca810aac1656497c46ee05bd`). The two public results here use only `propext`, `Classical.choice` and `Quot.sound`.

Run on Linux with Bash, Git, GNU coreutils, tar, Python 3 and the indicated Lean toolchain. Start at the root of this branch with the fork as `origin`. The source tree of 58 is extracted separately because the Round 5 staging manifest predates the Lean supplement.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/70-partite
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
audit=d387151802181d2f64e2ba4bb207ea3619ef379e
git fetch --depth=1 --no-tags origin "$audit"
mkdir "$tmp/58"
git archive "$audit:RamseyRelative/Parallel/58-audit" | tar -xf - -C "$tmp/58"
math="$tmp/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' "$tmp/58"/*.lean "$d"/*.lean | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$tmp/58/check-lean.sh" "$math" | tee "$tmp/run58.txt"
diff -u "$tmp/58/Lean.txt" "$tmp/run58.txt"
bash "$d/replay.sh" "$math" | tee "$tmp/run70.txt"
diff -u "$d/Replay.txt" "$tmp/run70.txt"
```

With a prepared mathlib checkout and the 58 object available locally, `bash "$d/replay.sh" "$math" --with-58` runs both checks. Omit the flag for the component alone. The component script rebuilds the 16 modules required by `HostData` from the pinned archive, then both local modules in a clean temporary directory. It treats warnings as errors and checks the audit list against the public theorems. [Audit70.lean](Audit70.lean) prints their types and axioms. The script runs leanchecker separately on both modules and with `--fresh` on the audit and all transitive imports. The [recorded component run](Replay.txt) includes the two source hashes. No compiled project artifacts are required.
