# Forcing a prescribed signing in an induced extension

[Pattern71.lean](Pattern71.lean) proves `Price58.R6.pattern_forcing`. Let $G$ be any finite $K_4$-free graph with a prescribed good signing $c$. A good signing is a symmetric Boolean function on vertex pairs with no monochromatic triangle. There is a **single finite signable $K_4$-free graph $H$** and an induced embedding $e:G\hookrightarrow H$ such that

$$
\{(t(e(x),e(y)))_{xy\in E(G)} \mid t \text{ is good on } H\}
= \{c|_{E(G)}, (\neg c)|_{E(G)}\}.
$$

The choice of inversion is global, including across disconnected components. Both prescriptions extend. For an edgeless graph the two edge restrictions coincide. No vertex or edge is required to exist.

The Lean equivalence is more precise about total functions. A function $z:U\times U\to\mathrm{Bool}$ is the pullback along $e$ of a good signing of $H$ **if and only if** it is symmetric and agrees with $c$ on every edge or with $\neg c$ on every edge. Values on nonedges and the diagonal can be changed freely subject to symmetry.

## Using the theorem

The only inputs are `{U : Type} [Fintype U] [DecidableEq U] {G : Graph U}`, the proof `h4 : Walk.FourFreeOn G Finset.univ` and the signing `c : Paint72 G`. Its fields are the function `c.c`, symmetry `c.sym` and triangle condition `c.good`. The construction takes the already proved [separated senders](Separated.md) internally.

For direct access to the witnesses use `P := pattern71 h4 c d` with any natural distance request $d$. The existential theorem uses $d=4$.

| Declaration | Guarantee |
| --- | --- |
| `P.H`, `P.four`, `P.signable` | A finite graph with decidable vertex equality, no four-clique and a good signing |
| `P.emb`, `P.induced` | An injection preserving and reflecting adjacency |
| `P.edge`, `P.distance` | Every walk from any old vertex to either endpoint of the reference edge has length at least $\max(4,d)$ |
| `P.read t` | Reference colour true selects $c$ on all old edges, false selects its inverse |
| `P.forces t` | One disjunction outside the quantifiers over old edges |
| `P.extend b` | A good signing with reference colour $b$ extending the chosen orientation on **all pairs** |
| `P.lift`, `P.realises_iff z` | Extension with independently specified symmetric nonedge values, and the exact restriction criterion |

These examples give a signing extending the input and show that any two old edges retain their equality relation. They were checked together in a temporary module.

```lean
import Pattern71
open Price58 Price58.R6

variable {U : Type} [Fintype U] [DecidableEq U] {G : Graph U}
  (h4 : Walk.FourFreeOn G Finset.univ) (c : Paint72 G)

example (d : ℕ) :
    let P := pattern71 h4 c d
    ∃ t : Paint72 P.H, ∀ x y, t.c (P.emb x) (P.emb y) = c.c x y := by
  intro P
  obtain ⟨t,_,h⟩ := P.extend true
  exact ⟨t,h⟩

example (d : ℕ) (x y u v : U) (xy : G.adj x y) (uv : G.adj u v) :
    let P := pattern71 h4 c d
    ∀ t : Paint72 P.H,
      t.c (P.emb x) (P.emb y) = t.c (P.emb u) (P.emb v) ↔ c.c x y = c.c u v := by
  intro P t
  rcases P.forces t with h | h <;> rw [h x y xy,h u v uv]
  simp
```

## Construction

1. Start with the disjoint union of $G$ and a fresh reference edge $R$. For each ordered adjacent pair $(x,y)$ use a private sender of signal distance $m=\max(4,d)$. Use a positive sender if $c(x,y)$ is true and a negative sender otherwise. Identify the two signal edges with $xy$ and $R$. Indexing both orientations avoids choosing an order on $U$. Symmetry makes their prescriptions consistent.
2. The four ports induce exactly two disjoint edges in the base and in each sender. `Glue72.base_iff` preserves every old adjacency and nonadjacency. By `Glue72.four`, overlapping copies introduce no four-clique. The base itself is four-free because every clique with at least three vertices lies in $G$.
3. Restrict any good signing of the glued graph to the sender for $(x,y)$. Its first signal agrees with $R$ exactly when $c(x,y)$ is true. The reference edge is shared by **all** copies, so its colour fixes the whole pattern.
4. Conversely fix a reference colour and prescribe any symmetric $z$ having the corresponding edge pattern. It is good on the base because globally inverting colours preserves the triangle condition. Each sender extends the two specified signals. The proof checks compatibility in both orientations on the whole interface. `Glue72.paint` then produces a good signing on this same $H$, preserving every pair value on the base.
5. For the distance bound give old vertices height zero and the two reference vertices height $m$. In each sender replace its height $j$ by $\min(m,\max(0,j-1))$. This agrees at all shared ports and changes by at most one along every edge. The bound therefore holds even for walks changing copies. It is a lower bound and does not require any such walk to exist.

## Pins and replay

This supplement starts at `f6316f0b246e745db4b81f779dd14e3d88fc055f` on `research/rr-71-negative`. The refreshed synthesis is still `ec36dac83749dea747cebcba658966d24645b8a3`. No earlier Lean source changed. The assembly tip `a21a487c56bf9e6e51dea5f64d61adc76ed36759` has the same `R6Contracts.lean` as the pinned interface.

| Dependency | Commit |
| --- | --- |
| 58 through `HostPrice` | `d387151802181d2f64e2ba4bb207ea3619ef379e` |
| 70 `Partite70` | `b04a3f7678a0f04d8a0deef312ff1a55879a50b0` |
| 71 `Negative71` and `Separated71` | `f6316f0b246e745db4b81f779dd14e3d88fc055f` |
| 72 through `Core72` | `2933f7856173d6a76df58a68269241bb071b285a` |
| 76 `R6Contracts` | `44291322ce6f39f10d31a222cea50eaa291fb119` |
| Lean 4.33.1, Lake and leanchecker | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib and its manifest | `0df444a360eaa60ab8c11dca51a86af692955474` |

Use the [mathlib preparation instructions](Separated.md#replay-and-pins) through the cache command, with this checkout at the repository root. The replay requires Bash, Git, tar, Python 3, GNU coreutils and cmp. With `math` set to that prepared checkout, run

```bash
set -euo pipefail
d=RamseyRelative/Parallel/71-negative
prev=f6316f0b246e745db4b81f779dd14e3d88fc055f
git cat-file -e "$prev^{commit}" || git fetch --no-tags --depth=1 origin "$prev"
(
  out=$(mktemp)
  trap 'rm -f "$out"' EXIT
  bash "$d/replay-pattern.sh" "$math" | tee "$out"
  diff -u "$d/PatternReplay.txt" "$out"
)
```

[replay-pattern.sh](replay-pattern.sh) compares the previous 71 sources against their pin and builds 46 modules in a clean temporary directory with warnings treated as errors. [AuditPattern71.lean](AuditPattern71.lean) checks the types and prints the axioms of all eight public declarations. The script verifies the list and permits only `propext`, `Classical.choice` and `Quot.sound`. The [transcript](PatternReplay.txt) includes the source hashes, individual kernel checks and `leanchecker -v --fresh AuditPattern71` with imports. Add `--with-58` after the mathlib path to replay the unmodified 58 audit separately and compare it byte for byte with its own transcript.
