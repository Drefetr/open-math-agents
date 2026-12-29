# Round 6 · 69 · Returning independent roots

**Lean source awaiting compilation.** The workspace failed during startup. [Replay.txt](Replay.txt) records the source comparisons and finite tests that ran. Elaboration, axiom reports, the replay script itself and kernel checking remain unverified. The same compilation limitation is recorded by [68](https://github.com/Drefetr/open-math-agents/tree/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen).

## Handoff to 77

Use the flat Std build, `import Audit69` and namespace `Erdos151.RamseyRelative.Gap`. [Audit69.lean](Audit69.lean) adapts the implicit rank of `thirteen_gap` and supplies seven public specializations with **no gap premise**. These are statements in the source pending replay.

| Name | Hypotheses and conclusion |
|---|---|
| `return_three_bound` | Under the host assumptions below, $n+10\le M(C)+\lvert X\rvert$. |
| `return_three` | The same assumptions and $\lvert X\rvert\le10$ give `Realized C (d.card allV)`. |
| `return_eleven` | At $\lvert X\rvert=11$ and $n=M(C)+1$, the jump is exactly thirteen and the actual remainder has order $M(C-3)$. |
| `iterated_thirteen` | For $q\ge3$ and $j\ge0$, $M(q)+4j+\lfloor j/3\rfloor\le M(q+j)$. |
| `independent_cubic_bound` | In any triangle-free extremizer at $C\ge6$, every independent subset of the cubics has size at most two. |
| `at_most_four_cubic` | In the same setting there are at most four cubic vertices in total. |
| `preceding_hit` | Under the four-point hit assumptions below, the remaining graph attains $M(C-2)$ with minimum degree at least four. Both earlier gap bounds are included. |

### The signed host

[ReturnThree.lean](ReturnThree.lean) uses an enumeration $d$ of the ambient labels, $n=d.\mathrm{card}(\mathrm{allV})$, `Host G`, `Side G H F`, and the cap $|U|\le C$ for every ambient `Safe G U`. The three-root conclusions take $C\ge6$, `Independent G D`, $|D|=3$, $F(z)\leftrightarrow\neg D(z)$ for every label, and `RootCover G H D F X`. The latter has exactly three fields.

* `inside` gives $X\subseteq F$.
* `bare` puts $u$ in $X$ whenever $r\in D$, $u\in F$ and $ru$ is an ambient edge with no marking witness.
* `link` requires $u\in X$ or $v\in X$ for $r\in D$, $u,v\in F$ with $ru,rv,uv\in G$ and $uv\notin H$.

The result applies to the requested $K_4$-free hosts. The argument uses no clique restriction, common links, execution history or induction on host caps. The comparison graph can change all labels and edges.

For any $H$-independent $I\subseteq F-X$, `side_safe` handles edges and triangles internal to $I$. Independence of $D$ excludes root-root edges. A surviving spoke is marked in the ambient graph. In a triangle at a root, both other points must belong to $I$, so their edge would violate the link cover. Hence $D\cup I$ is safe. With disjointness, `card_union` gives $|I|+|D|\le C$. With complementary support, `side_realized` and the two partitions give

$$
 |F-X|\le M(C-|D|),\qquad n=|D|+(|X|+|F-X|).
$$

For three roots the jump at $C-3$ pays thirteen labels. The only subtraction of ranks is justified by $C\ge6$. At cost eleven and order $M(C)+1$, both inequalities are tight.

### Iteration and degree restrictions

[TripleBudget.lean](TripleBudget.lean) takes $\lfloor j/3\rfloor$ three-step jumps between maxima and applies 59's `iterated_gap` for the remainder. For $j+3\le C$ the combined allowance is

$$
 A(C,j)=\max\{\mathrm{strongBudget}(C,j),4j+\lfloor j/3\rfloor\}.
$$

In an extremizer, `closed_cost` gives $|N[I]|\ge A(C,|I|)$ when $|I|+3\le C$. For three independent vertices at cap $C\ge6$ this gives thirteen. The degree-sum version of the same loss bound forces three independent vertices to have total degree at least ten. Equality forces disjoint closed neighbourhoods. By 59's two-point `common_neighbour`, a vertex has at most one cubic neighbour. Choosing a cubic therefore blocks at most two cubic labels. Five would allow three independent choices.

For the preceding-rank conclusion assume $C\ge8$, $M(C)=M(C-1)+4$, `Good d (C-1) Q` and $d.\mathrm{card}(\mathrm{allV})=M(C-1)$. Let $D$ have size four and meet every independent set of size $C-1$ in $Q$. The hit need not be independent. Its complement has cap $C-2$ and order $M(C-2)$ by the one-step lower bound and the exact complement count. The last two jumps cost four apiece. The three- and four-step jumps therefore imply

$$
 M(C-3)+5\le M(C-2),\qquad M(C-4)+10\le M(C-2).
$$

Deleting a closed neighbourhood **inside** the complement reduces the cap again, so the internal degree is at least four. Every cubic belongs to the hit. An outside degree-four vertex has no edge to it. The closed neighbourhood of a cubic is such a hit, so distinct cubics are adjacent and there are at most two in this preceding graph.

## Exact scope of the parameterized interface

The two core modules import no code from 68. Each of the seven specializations above has an `_of_gap` version with the extra first explicit argument

```lean
(gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
```

The following additional exports retain this argument. Supply `(fun q hq => thirteen_gap (q := q) hq)` after importing `Thirteen`.

| Export | Remaining premises |
|---|---|
| `two_block_triples` | $1\le p\le q$, $3\le q$, arbitrary natural $j$. |
| `triple_budget_gap`, `triple_repair` | $j+3\le C$. Repair also takes `Realized (C-j) r` and $n\le r+A(C,j)$. |
| `return_budget` | The host, cap, independent roots, complement and cover above with arbitrary $j=\lvert D\rvert$, $j+3\le C$ and $j+\lvert X\rvert\le A(C,j)$. |
| `triple_closed`, `closed_three` | `Good d C Q` of order $M(C)$ and an independent $I$. The former takes $\lvert I\rvert+3\le C$, the latter $C\ge6$ and $\lvert I\rvert=3$. |
| `degree_sum_three` | The same extremizer, $C\ge6$ and an injective independent family indexed by `Fin 3`. |
| `preceding_incidence`, `preceding_cubics` | The preceding extremizer and last-step equality at $C\ge8$. Only incidence needs a specified four-point hit. |

Four core exports need no gap. `return_safe` takes the host, side, independent roots, cover and independent subset of the remainder. `return_cap` uses the ambient cap and disjoint supports. `return_restriction` uses complementary supports for the exact order. `cubic_row_bound` takes a triangle-free extremizer at $C\ge5$ and a vertex.

## Replay and provenance

The source `research/rr-60-synthesis` refreshed at `ec36dac83749dea747cebcba658966d24645b8a3`, exactly the reference. The assigned branch was absent. The GitHub connector created `research/rr-69-return` at that commit. Only this folder changed. The three source files first appeared at [10063f3e8608](https://github.com/Drefetr/open-math-agents/commit/10063f3e8608b161f5bf75ca24eaad2011ea2245).

The paper inputs are [60 §§1–2](../60-synthesis/Bridge.md), [48 §5](../48-synthesis/Bridge.md) and [54 §§1–2,8](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md). [replay.sh](replay.sh) follows [59's replay](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/replay-credit.sh). The pins below must be available as Git objects.

| Input | Commit |
|---|---|
| 11 · enumeration and compatibility patch | `ec9b64e9a31d416ab6b52807d5f125047a6f5e44` |
| 23 · rank | `d088ac2f4782c3dd9467429fe48c237daf92fa74` |
| 47 · assembly and original input hashes | `60548606f9a36fb06b48ee57ce06d75a68ba2df0` |
| 48 · graph sources and Four | `ef91ca1297a9101534ebece183f110f9645d2282` |
| 59 · four-point proof | `d4842674e2416166b135930b6c569a277825db1a` |
| 59 · merge | `9aea11366e58f10a979aa898329775920fad68a4` |
| 59 · credits | `1ad943d7bbf570823dad75738c089bb58ca2e0e5` |
| 68 · Fifteen and Thirteen | `f0ba6b2965d2e38f6650a7f7b04accb4e4470513` |

Use Bash, Git, GNU coreutils, patch, diff, grep, sed, Python 3 and Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with its bundled `leanchecker`. From the repository root run

```bash
bash RamseyRelative/Parallel/69-return/replay.sh
```

The default stages 42 modules from text in a new temporary directory. It checks the original inputs, patches only the temporary Capacity copy, checks 59's three manifests and verifies [Inputs.sha256](Inputs.sha256). It requests 27 signatures and axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. It runs the checker on each module and then `leanchecker -v --fresh Audit69`. A timeout, error or missing report leaves verification incomplete.

* `--sources` stops before Lean after the source and inventory checks.
* `--core` omits 68 and uses a disposable audit of the 20 parameterized-module exports, including the four gap-independent results.
* `node RamseyRelative/Parallel/69-return/check.cjs` runs a separate finite test. It fixes three independent roots on seven labels, considers every graph, every supported side and cover, and checks ambient safety for each surviving independent set. It counts negative controls with each cover condition dropped in turn. It also tests matchings on five labels and the iteration identity through $j=100000$. No finite output enters a Lean proof.
