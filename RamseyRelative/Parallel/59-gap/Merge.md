# The two-block merge and its iteration

For natural numbers $1\le p\le q$, $q\ge3$ and $j\ge0$, [Balanced.lean](Balanced.lean) proves

$$
\boxed{ M(p+q+j)\ \ge\ M(p)+M(q)+p+1+4j. }
$$

Here $M(r)$ is the maximum order of a finite simple triangle-free graph with independence at most $r$. There is a triangle-free **witness of exactly the displayed lower order** at cap $p+q+j$ containing a four-cycle. [Maximum.lean](Maximum.lean) proves existence of $M$ and [Threshold.lean](Threshold.lean) identifies $R(3,r+1)=M(r)+1$. There are no additional existence, criticality or gap assumptions.

## Entry points

Import `Balanced` and open `Erdos151.RamseyRelative.Gap`. The main declarations have these signatures.

```lean
two_block {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) :
  M p + M q + p + 1 ≤ M (p + q)

two_block_iterated {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
  M p + M q + p + 1 + 4 * j ≤ M (p + q + j)

two_block_witness {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
  WithSquare (p + q + j) (M p + M q + p + 1 + 4 * j)

two_block_threshold {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
  R3 (p + 1) + R3 (q + 1) + p + 4 * j ≤ R3 (p + q + j + 1)
```

For graphs with exposed edges and $k$ available anchors, [Merge.lean](Merge.lean) gives a more general local result. From `A : Block p n k`, `B : Block q m k` and `W : Witness B`, `merge_blocks` gives `WithSquare (p+q) (n+m+k+2)`. Extremality enters only in supplying those inputs at the desired orders.

## Proof

The construction formalises [39, Balanced §§1–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md). One deterministic rule for refilling the matching works for both three-site cases.

### Choose the edges and the anchors together

[Critical.lean](Critical.lean) fixes the enumeration of an extremizer at cap $r$ and minimises the sum of its degrees over all admissible edge relations. Erasing an edge $ab$ preserves simplicity and triangle freedom. It strictly lowers the sum since one row loses $b$ and no row increases. Thus the erased graph has an independent set of size greater than $r$. It contains both $a,b$, since otherwise it would be independent in the original graph. Removing the two endpoints leaves at least $r-1$ independent points outside both endpoint neighbourhoods. This holds for **every edge of the same minimizer**.

Choose such minimizers $P,Q$ at caps $p,q$. Expose edges $ab$ and $cd$, leaving exteriors $P_0,Q_0$. Write $A,B$ for the rows from $a,b$ into $P_0$, and $C,D$ for those from $c,d$ into $Q_0$.

- In $P$, the complete bipartite graph on two parts of size $p$ gives $M(p)\ge2p>p$, so an edge exists even at $p=1$.
- In $Q$, use an edge of a four-cycle if one exists. Its two other vertices $z,w$ are adjacent and have no common neighbour. Otherwise $2M(q)\ge 8q-8>5q$ by the previous four-point family. The low-degree theorem supplies a vertex $c$ with three distinct neighbours $d,z,w$. A common exterior neighbour of $z,w$ would give a four-cycle. This argument already works at $q=3$.

Thus $z,w\in C\cup D$ and the outer rows $R=N_{Q_0}(z)\setminus(C\cup D)$ and $S=N_{Q_0}(w)\setminus(C\cup D)$ are disjoint. Since $p-1\le q-1$, [Prepare.lean](Prepare.lean) chooses $k=p-1$ independent anchors $x_i$ in $P_0$ and $y_i$ in $Q_0$ missing the respective endpoint rows. [Block.lean](Block.lean) indexes both injectively by the same type `Fin k`. For $p=1$ this type is empty.

### Install the edges

[Matching.lean](Matching.lean) joins $x_i$ to $y_i$ and adds mutually independent vertices $f_i$, each seeing the union of the two **original exterior** neighbourhoods of its mates. Each such neighbourhood is independent within its block. No matching edge can lie inside the union because the anchors in each block are independent. The matching itself creates no triangle because the two index maps are injective.

Use the six-cycle $0,2,3,1,4,5,0$ and chord $01$. No site meets an $f_i$. Put $X_T=\{x_i:y_i\in T\}$. [MergeRows.lean](MergeRows.lean) defines these rows.

| Site | Lean port | In $P_0$ | In $Q_0$ |
|---|---|---|---|
| 0 | `a` | $A$ | $R$ |
| 1 | `b` | $B$ | $S$ |
| 2 | `c` | $X_S$ | $C$ |
| 3 | `d` | $X_R$ | $D$ |
| 4 | `e` | $A$ | $C$ |
| 5 | `f` | $B$ | $D$ |

The checked `Four.four_more` and the triangle criterion supply independence and disjointness on the right. On the left, the endpoint rows are disjoint and miss all anchors. Injectivity and $R\cap S=\varnothing$ separate $X_R,X_S$. A matching edge cannot occur inside a row because sites 2 and 3 miss all right anchors and the other sites miss all left anchors. This proves triangle freedom.

### Refill and count

Fix any independent set. Keep the selected exterior vertices. For each selected $f_i$ add $x_i$ if it was absent, and otherwise add $y_i$. The matching guarantees that the latter choice is free. Forget the matching edges when counting in $P_0$ and $Q_0$. The definition of the neighbourhood of $f_i$ protects all old selections, and anchor independence protects all concurrent additions. The resulting independent sets $I,J$ have combined size exactly the original number of non-site vertices.

Every missed endpoint row stays missed. In addition, whenever sites 0 and 3 are both selected, $J$ still avoids $R$. Indeed site 0 excluded the original points in $R$. Any newly inserted $y_i\in R$ requires the original selection of $x_i$, forbidden by $X_R$ at site 3. Sites 1 and 2 protect $S$ in the same way. This is the step where the two redirected rows are essential.

[PortBound.lean](PortBound.lean) counts the sites by the three disjoint edges $01,23,45$. Without 4 or 5, a selected site in $01$ allows adding an endpoint in $P$, and one in $23$ allows adding an endpoint in $Q$. With 4 or 5, both blocks can add one endpoint. A third site forces one of exactly two triples.

- **034** misses $A$ in $P$ and $C,D,R$ in $Q$. Add $a$ in $P$, and $z$ and its nonadjacent endpoint in $Q$.
- **125** misses $B$ in $P$ and $C,D,S$ in $Q$. Add $b$ in $P$, and $w$ and its nonadjacent endpoint in $Q$.

For example, in 034 the set $J$ misses both endpoint rows, so it excludes $z$. It also misses every neighbour of $z$ in the exterior, since the neighbours outside the endpoint rows lie in $R$. Triangle freedom ensures $z$ sees exactly one endpoint, leaving the other available. The same reasoning applies to $w$ in 125.

In each case the two original graphs accommodate at least as many independent points as the merged selection. Hence its size is at most $p+q$. The new sites contain the cycle $0,1,3,2,0$. The order is

$$
 (M(p)-2)+(M(q)-2)+(p-1)+6=M(p)+M(q)+p+1.
$$

The inequality uses [Gap.iterated_gap](Gap.lean) at cap $p+q$ for the final $4j$. The exact witness uses `iterate_square` on the merged graph. Both include $j=0$.

## Handoff to the bridge

[Budget.lean](Budget.lean) applies the theorem with the smaller of $j,q-j$ first. For $1\le j\le q-3$ and any $n\le M(j)$, `merge_credit` gives

$$
 M(q)\ge M(q-j)+n+\min(j,q-j)+1 .
$$

Combining this with $M(j)\ge4j-4$ for $j\ge3$ and the iterated four-point bound gives the full basic budget of [Bridge §1](../48-synthesis/Bridge.md), including the zero case.

$$
 g_q(j)=4j+\max\{0,\min(j,q-j)-3\},\qquad
 M(q)\ge M(q-j)+g_q(j)\quad(0\le j\le q-3).
$$

Use `budget_repair` on a realized order at residual cap $q-j$. On an extremal triangle-free graph of cap $q$, `closed_budget` gives $|N[I]|\ge g_q(j)$ for every independent set $I$ of size $j$ in that range. Equality gives the exact difference and an extremal remainder by `budget_tight`. By `budget_missed_top`, each row independent on that remainder misses some independent set of size $q-j$ there.

[DegreeBound.lean](DegreeBound.lean) proves `at_most_six_cubic` at $q\ge8$. The earlier common-neighbour result ensures each vertex has at most one degree-three neighbour. From seven degree-three vertices one could therefore choose four independent ones, each choice excluding at most two candidates. Their closed neighbourhoods would cost at most 16 vertices together. The new bound gives at least $g_q(4)=17$, a contradiction. This needs no separate small Ramsey order.

All these arguments concern triangle-free orders. They use no hypothesis on a signed host. The first remaining bridge problem from the [one-block report](README.md#boundary-of-the-result) persists at $j=1$, where the basic budget remains four. A stronger numerical credit obtained by substituting a particular order in `merge_credit` requires its own verified lower bound.

## Reproduction

The refreshed synthesis at `ef91ca1297a9101534ebece183f110f9645d2282` was unchanged. The continuation starts from the verified four-point commit `d4842674e2416166b135930b6c569a277825db1a` on `research/rr-59-gap`. All changes stay in `RamseyRelative/Parallel/59-gap/`. The earlier Lean sources, audit, transcript and replay script are unchanged.

Use native Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, on Linux x86-64 with Bash, Git, GNU patch, coreutils and Python 3. The [original input pins](README.md#reproduction-and-provenance) are unchanged. From the repository root, fetch missing historical pins if necessary and run

```bash
set -euo pipefail
git fetch --no-tags origin ec9b64e9a31d416ab6b52807d5f125047a6f5e44 \
  d088ac2f4782c3dd9467429fe48c237daf92fa74 60548606f9a36fb06b48ee57ce06d75a68ba2df0
d=RamseyRelative/Parallel/59-gap
out=$(mktemp -d)
timeout 1200s bash "$d/replay-merge.sh" > "$out/merge"
diff -u "$d/MergeReplay.txt" "$out/merge"
```

[replay-merge.sh](replay-merge.sh) builds in a fresh temporary directory, applies the pinned compatibility patch to its temporary Capacity copy, checks all 20 historical module hashes against the prior transcript, and compares the earlier 55 signature and dependency reports. [AuditMerge.lean](AuditMerge.lean) imports both the previous audit and all new proofs. It prints the definitions and checks every new public theorem with `#check` and `#print axioms`. Each compilation uses `lean -j2` and each module is replayed with `leanchecker -v`. Both have individual 90-second limits. The final `leanchecker -v --fresh AuditMerge` replays all imports from an empty environment with a 600-second limit. The script imposes no additional memory bound. Timeout or incomplete verification fails the replay.

**Checked run.** [MergeReplay.txt](MergeReplay.txt) records all 31 successful compilations and individual kernel replays, followed by the fresh replay with imports. All 20 previous hashes and the previous audit matched. Of the 29 additional public theorems, one has no axioms, one uses only `propext`, and 27 use `propext`, `Classical.choice` and `Quot.sound`. This last group includes `two_block_iterated`. The full run took 265.05 seconds with maximum child RSS 968,032 KiB measured by Python 3.12.16. The graph arguments and finite case splits are checked by Lean's kernel. No external solver or search result is assumed.
