# 110 · Reusable Ramsey merge on actual graphs

**All four fields of `Forest86.Rules` are proved for the project's `Gap.M`.** The result applies to all valid trees of [86](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md). Each node with two internal children earns one extra vertex. The graph obtained by the double merge can itself be used at the next node.

This work starts from [94](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba) on `research/rr-94-synthesis`. Its tree is `05d868069cad3235d1ec9783d77e9770db1e0292`. The refreshed head matched this base. No participant branch was merged. The only additions are under `RamseyRelative/Parallel/110-prepared/` on `research/rr-110-prepared`.

## 1. Lean statements

Import [Iterate110](Iterate110.lean) and open `Prepared110` and `Erdos151.RamseyRelative.Gap`. Here $M(q)$ is the verified maximum order of a finite triangle-free graph of independence at most $q$, equal to $R(3,q+1)-1$. The development uses [59's actual graph and maximum](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md).

```lean
prepared_double {p q u v : Nat} (a : Prepared p u) (b : Prepared q v) :
  Prepared (p+q) (u+v+min p q+2)

prepared_single_ordered {p q : Nat} (hp : 1 ≤ p) (hle : p ≤ q) (hq : 3 ≤ q) :
  Prepared (p+q) (M p + M q + p + 1)

prepared_promote {p : Nat} (hp : 3 ≤ p) :
  Prepared (p+1) (M p + 4)

rules : Forest86.Rules M Prepared
```

`Prepared q n` is `Nonempty (Frame q n)`. The stronger graph constructor [doubleFrame](Double110.lean) takes actual frames at $(p,u),(q,v)$ with $p\le q$ and returns a frame at $(p+q,u+v+p+2)$. The theorem `double_adj` identifies every adjacency with that of `joined` under a bijection with explicit inverse. The theorem `double_anchors` recovers every intended anchor. Choice in this constructor numbers the anchor list. Both input orders may be subextremal. Swapping the inputs gives the displayed symmetric proposition.

[Basic110](Basic110.lean) represents the graph on the sum of an enumerated exterior $E$ and two copies of `Bool`, one for each exposed edge $u_i v_i$. The four ends induce exactly these edges. The frame stores $2\le q$, order $n$, simplicity, triangle freedom and the cap. `Frame.cap` bounds each independent predicate's cardinality, `Frame.exterior_order` gives $|E|+4=n$, and `prepared_bound` gives $n\le M(q)$.

A function $z:E\to\mathrm{Zone}$ partitions $E$ into ten disjoint named fibres and an unused fibre. Juxtaposition denotes union.

| $i$ | $L_i$ | $D_i$ | $R_i$ | $S_i$ |
|---|---|---|---|---|
| 0 | $LUT_0$ | $DVT_1$ | $RH$ | $SK$ |
| 1 | $LHT_1$ | $DKT_0$ | $R$ | $S$ |

The exterior rows of $u_i,v_i$ are definitionally $L_i,D_i$. The points $r\in T_0,s\in T_1$ have exact exterior rows $\{s\}\cup R_0,\{r\}\cup S_0$. In particular they are adjacent. The endpoint rows give their contacts $u_0,v_1$ and $v_0,u_1$, respectively. Each entry is independent by triangle freedom, using $R_1\subseteq R_0,S_1\subseteq S_0$ for the last two. The injective anchor list indexed by $\mathrm{Fin}(q-2)$ is independent and misses every endpoint row. The anchors are allowed to meet $R,S$.

**Sharp budget condition.** In fact `Frame.anchor_hits` forces distinct anchors in $R$ and $S$. If no anchor saw $r$, then $r,v_0,u_1$ together with all $q-2$ anchors would be independent of size $q+1$. Here $r$ is outside the anchor list because it sees $u_0$. Thus an anchor sees $r$, and it must lie in $R$ since $s$ and $H$ are excluded by the endpoint rows. Use $s,u_0,v_1$ for $S$. The zones are disjoint, so $q-2\ge2$. Conversely promotion from $q-1$ works for every $q\ge4$. Hence `prepared_iff` proves
$$
 (\exists n,\ \mathrm{Prepared}\ q\ n)\quad\Longleftrightarrow\quad q\ge4.
$$
The stored guard $2\le q$ already makes the anchor subtraction exact. The stronger lower bound follows from the graph axioms.

## 2. Double merge proof

Let $2\le p\le q$. Delete all four exposed ends on each side. Write $A_i,B_i$ for the left endpoint rows and use the table above on the right. Match every left anchor $x_j$ to the corresponding right anchor $y_j$, reserving the remaining right anchors. Join each pair and add an independent vertex $f_j$ for it with row $N(x_j)\cup N(y_j)$ in the two **original exteriors**. This includes any contacts with the old right $r,s$. Write $X_W=\{x_j:y_j\in W\}$. On right anchors $R_i$ agrees with $R$ and $S_i$ with $S$, since anchors avoid $H,K$. Add the following sites twice, indexed by $i$.

| Site | Left | Right | Within-copy neighbours |
|---|---|---|---|
| $0=a$ | $A_i$ | $R_i$ | 1, 2, 5 |
| $1=b$ | $B_i$ | $S_i$ | 0, 3, 4 |
| $2=c$ | $X_S$ | $L_i$ | 0, 3 |
| $3=d$ | $X_R$ | $D_i$ | 1, 2 |
| $4=e$ | $A_i$ | $L_i$ | 1, 5 |
| $5=f$ | $B_i$ | $D_i$ | 0, 4 |

No site sees a matching vertex $f_j$. From copy zero to copy one add just $(0,3),(1,2),(2,0),(3,1)$. The resulting order is

$$
 (u-4)+(v-4)+(p-2)+12=u+v+p+2 .
$$

**Triangle freedom.** [Shape110](Shape110.lean) uses `Gap.field_shape` on the matched exteriors. Injectivity makes the new cross edges a matching, and anchor independence prevents any such edge inside a new matching vertex's neighbourhood. The site graph consists of two bipartite graphs joined by a matching. Every left and right site row is independent. At sites 2 and 3 the right row avoids all right anchors, and at every other site the left row avoids all left anchors. Thus a matched pair cannot lie in a site row.

For adjacent sites within a copy the right rows are disjoint by the zone table. On the left use disjointness of $A_i,B_i$, anchor clearance and injectivity to separate $X_R,X_S$. Across copies each left comparison is an endpoint row against anchors. On the right the four intersections to exclude are $R_0\cap D_1,S_0\cap L_1,L_0\cap R_1,D_0\cap S_1$. The first two vanish by `Forest86.compatibility`, the others by containment in the corresponding line-zero rows. This checks all mixed triangles.

**One simultaneous refill.** [Restore110](Restore110.lean) restricts an independent selection to the matched exteriors and the two site lists. Apply `Gap.refill` once. For each selected $f_j$, take $x_j$ when absent and $y_j$ otherwise. The matching ensures the replacement is unused. The neighbourhood rule protects old selections and the anchors on either side are independent together. Forgetting the matching edges gives independent exterior sets $I,J$ whose sizes sum to the original non-site count. Every missed endpoint row stays missed. Sites 0 and 3 together preserve avoidance of $R_i$ on the right. In fact site 0 forbids every original hit, and a newly selected $y_j\in R_i$ requires the original $x_j\in X_R$, forbidden by site 3. Sites 1 and 2 protect $S_i$ in the same way.

**Restoration.** The code translates the actual site predicates to `Forest86.Pick`, proving the size identity, internal constraints and crossing constraint. In a copy the left request fires on any of $0,1,4,5$ and the right on any of $2,3,4,5$. Each request supplies an endpoint whose row is missed. In the absence of a triple, `Forest86.requests` bounds the selection by these two requests. On either side the endpoints returned from the two different edges are mutually nonadjacent.

The only triples are $034$ and $125$. The four cross edges forbid two triples. For $034$ return the left endpoint with row $A_i$. The right selection misses $L_i,D_i,R_i$, hence excludes both special vertices and every neighbour of $r$ in the exterior by `Forest86.restore`. Insert $r$ and use its non-neighbour $v_0$ or $u_1$ in the triple's pair. For $125$ use $B_i$, the misses $L_i,D_i,S_i$, and $s$ with $u_0$ or $v_1$.

The other copy can still return one left endpoint when requested. Its remaining cost is bounded by the indicator for **one specified right row**, via `Forest86.forced`.

| Triple | Its copy | Excluded in other copy | Other right request | Return if requested |
|---|---|---|---|---|
| 034 | 0 | 1, 3 | 2 or 4 | $u_1$ |
| 034 | 1 | 0, 2 | 3 or 5 | $v_0$ |
| 125 | 0 | 0, 2 | 3 or 5 | $v_1$ |
| 125 | 1 | 1, 3 | 2 or 4 | $u_0$ |

For example, after excluding 1 and 3, if 2 and 4 are also absent only the adjacent sites 0 and 5 remain, payable on the left. The other exclusion leaves 1 and 4 if neither 3 nor 5 occurs. Thus both right endpoints, whenever taken, miss the **same** inserted special vertex. The cap proofs on the two original graphs now pay for the entire selection. This proves `double_bound` and, with the shape proof, `joined_good`.

## 3. Closure on this graph

Write $j_i$ for site $j$ of copy $i$. Expose $u'_i=2_i,v'_i=3_i$ and take $r'=0_0,s'=1_0$. In [Expose110](Expose110.lean) the maps `relabel` and `unpack` are inverse on all labels. They leave the matched exteriors unchanged and separate the twelve sites into eight exterior sites and four ends. The new fibres are

$$
\begin{aligned}
 L' &= L\cup X_S\cup\{0_1\}, & D' &= D\cup X_R\cup\{1_1\},\\
 H' &= H, & K' &= K,\\
 U' &= U, & V' &= V,\\
 T'_0 &= T_0\cup\{r'\}, & T'_1 &= T_1\cup\{s'\},\\
 R' &= R\cup A_0\cup\{5_0\}, & S' &= S\cup B_0\cup\{4_0\}.
\end{aligned}
$$

All unprimed zones are on the right. This retains the old $r,s$ in $T'_0,T'_1$. All four left contributions are disjoint by the endpoint and matching properties proved above. The matching vertices and $4_1,5_1$ are unused by the zones.

The two exposed edges are induced together. On the matched exteriors the rows of $2_i,3_i$ are $X_S\cup L_i,X_R\cup D_i$. The additional neighbours among the eight remaining sites are as follows.

| End | Additional neighbours |
|---|---|
| $2_0$ | $0_1,r'$ |
| $3_0$ | $1_1,s'$ |
| $2_1$ | $0_1,s'$ |
| $3_1$ | $1_1,r'$ |

The exact exterior rows of $r',s'$ are $\{s'\}\cup R'_0,\{r'\}\cup S'_0$. In particular the contacts to both pairs of ends come from the actual local and cross edges. `prime_end`, `prime_r`, `prime_s` and `prime_adj` check these assertions for all kinds of labels.

Keep all $q-2$ right anchors, the $p-2$ new matching vertices, and $4_0,4_1$. A matching vertex misses every right anchor by their independence. The last two sites miss the right anchors, matching vertices, exposed ends and each other. The old right anchors and matching vertices also miss all exposed ends. There are exactly $p+q-2$ distinct anchors. [Double110](Double110.lean) indexes these slots bijectively, using the finite cardinality identity to prove surjectivity. Pulling back the entire graph along `relabel` supplies the frame. This finishes the graph construction with no extremal assumption on either input.

## 4. Starting the recursion

[Seed110](Seed110.lean) uses the same exposed six-site output on both starting rules. [Certify110](Certify110.lean) transfers a graph to the frame representation by an injection of equal finite order that checks every adjacency. In this application it exposes $23,45$ in that order and uses $0,1$ as special vertices.

For clarity, [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Prepare.lean) provides the input proof. At positive rank $p$, $M(p)\ge 2p$ ensures an edge. In a least-edge extremizer deleting any edge permits an independent set larger than the budget, necessarily using both ends. The rest supplies $p-1$ independent anchors clear of both rows. On the right at $q\ge3$ either a four-cycle supplies two adjacent witnesses, or choose an edge at a vertex of degree at least three and use two further neighbours. Such a vertex exists since maximum degree two would give $2M(q)\le 5q$, contrary to $M(q)\ge4q-4$. Without a four-cycle the two further neighbours cannot have a common neighbour in the common non-neighbourhood of the ends. Thus the two witness rows $R,S$ there are disjoint. The witnesses belong to the union of the endpoint rows $L^*,D^*$. Missing those two rows and a witness row permits restoring that witness and its nonadjacent endpoint.

* **Single.** Match $p-1$ anchors using a prefix of the full list of $q-1$ right anchors. Delete two ends per side and use one six-site copy with right rows $R,S,L^*,D^*$ and left endpoint rows $A,B$. The same refill works. A triple restores one left endpoint, a right witness and its nonadjacent endpoint. Smaller selections are covered by the ordinary endpoint requests. These arguments and triangle freedom are `Gap.merge_good`. Set $L=L^*,D=D^*,H=A,K=B,U=X_S,V=X_R$, retain $R,S$ and put $T_0=\{0\},T_1=\{1\}$. The rows follow pointwise from the six-site table. In particular the redirects occur only on sites 2 and 3. All right anchors, including the unmatched ones, together with the matching vertices give $p+q-2$ clear anchors. The order gain is $-4+(p-1)+6=p+1$, even for $p=1$.
* **Promotion.** Replace only the right edge with the six sites, omitting left contacts and matching. The sites' exterior rows are $R,S,L^*,D^*,L^*,D^*$. Adjacent rows are disjoint and each row is independent. Any two independent sites permit restoring an endpoint. Either triple permits a witness and an endpoint. Thus the cap increases by at most one, as checked by `Four.four_more`. In the same exposure $H,K,U,V$ are empty and the $q-1$ old anchors suffice. Order increases by four.

The starting constructors `single_blocks` and `promote_block` also accept actual nonextremal `Block` inputs with the stated anchor counts and a `Witness` on the right. Only the ordinary maximum-order corollaries choose fresh extremizers.

## 5. Consequences and limitations

[Iterate110](Iterate110.lean) supplies `rules`, `iterate` and `paired` with no remaining rule hypotheses. A valid tree has leaves of rank at least three. Let $c$ be its total rank. At a leaf of rank $a$, the raw value is $M(a)$. Each internal node sums the child values and adds the smaller child rank plus one. Write $W$ for the resulting root value plus the number of nodes with two internal children. Then $M(c)\ge W$, and for a nonleaf the theorem also supplies a prepared witness of order at least $W$. Indeed use the single merge if either child is a leaf and merge the actual prepared witnesses otherwise. By `Tree.count`, the extra term at a nonleaf equals the number of sibling leaf pairs minus one. If that pair count is $\lfloor k/2\rfloor$ on $k$ leaves, `paired` gives the corresponding bonus. No particular tree shape or rank sorting is needed for `iterate`.

Three directly reusable conclusions are checked.

* `four_equal` gives a prepared graph at $4p$ of order $4M(p)+4p+4$ for $p\ge3$. `two_promotions` gives a prepared graph at $p+q+2$ of order $M(p)+M(q)+p+11$ for $3\le p\le q$, recovering [65 §3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md).
* `strict_prepared` needs just **one** ceiling from [94 §6](../94-synthesis/Bridge.md). If $M(2p)\le2M(p)+p+1$, doubling a prepared $(p,n)$ gives $2n+p+2\le M(2p)$, so $n+1\le M(p)$. Alternatively if $p\ge3$ and $M(2p+1)\le2M(p)+p+5$, merge it with a promotion at $p$ to get $n+M(p)+p+6\le M(2p+1)$, again giving strictness. `strict_tree` applies this to every internal root. `strict_split` applies the even ceiling to a single split, also for a smaller rank of one or two.
* `contacts` gives the numerical implication for [94 §3](../94-synthesis/Bridge.md). Suppose the pieces have total size $b$, the distinct outside neighbours of the chosen tops number $x$, the other exterior size is $w$, and $M(c+h)<b+x+w$ with $w\le M(h)$. Then

$$
 b+x\ge W+1+\mathbf{1}_{h>0}\big(\min(c,h)+1\big).
$$

At zero slack use $M(0)=0$. Otherwise merge budgets $c,h$ by `Gap.two_block`. If the root is internal and there is a prepared graph at $h$ of some order $m\ge w$, `prepared_contacts` improves the last summand to $\min(c,h)+2$ by merging this witness with the actual root output. A bare order comparison $w\le M(h)$ by itself gives no such prepared witness.

**Scope of the paper application.** In a least-cap failure, anticomplete pieces let one unite their tops. The remaining exterior avoiding their neighbourhoods has ambient rank at most the slack $h$. For positive total piece rank, smaller-cap comparison on that exterior gives the order premise, since intrinsic safety implies ambient safety. This interpretation and the hypotheses producing the pieces or the balanced ceilings are outside the new Lean statements. No minimum-marked, minimum-bare, maximum-bare or signing assumption enters any merge. Global minimum marks enters the argument of 94 when deducing unsignability of nontrivial marked components. Neither secondary choice is used here.

**First unresolved implication and hand-off to 111.** The recurrence now has all its graph inputs. A general first failure still need not supply a decomposition with a sufficient order gain. In particular a connected spanning marked graph has no second component to use in that argument. For the six-constraint case it would suffice to force a prepared graph of order $M(p)$ under the balanced obstruction, or to beat either ceiling independently. No such forcing lemma is established here. For synthesis import `Iterate110`, use `Prepared110.iterate` for arbitrary trees and `Prepared110.strict_tree` for the balanced test. Retain a prepared witness at the slack budget when applying `prepared_contacts`. The unrestricted $K_4$-free comparison remains open.

## 6. Checks and reproduction

[The pin list](Pins.txt) records the exact commits. Use Lean 4.33.1 for Linux x86-64, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `leanchecker`, Git, Python 3.12, GNU patch and coreutils. From the repository root on this branch run

```bash
set -euo pipefail
d=RamseyRelative/Parallel/110-prepared
mapfile -t pins < <(cut -d' ' -f1 "$d/Pins.txt")
git fetch --no-tags origin "${pins[@]}"
out=$(mktemp -d)
python3 -B "$d/replay.py" > "$out/log" 2>&1
diff -u "$d/Replay.txt" "$out/log"
```

Skip the fetch if the objects are already present. [replay.py](replay.py) stages the shared Lean inputs from Git objects in a fresh temporary directory. It reads the six applicable synthesis manifests from the fixed 94 tree, checks the participant pins and staged blob identities, checks 47's manifest, patches the temporary Capacity copy with zero fuzz and checks the 68 and 69 manifests. The module named `Four` is from 48. The script uses [94's pinned build function](../94-synthesis/lean.py) on the full 44-module shared base, `Forest86`, `Audit86`, `Joint94` and the nine new modules. No mathlib group or unrelated Round 8 branch is needed. Source staging here projects the required inputs directly, so it also works with shallow histories. For the larger historical tree verification see [94's staging instructions](../94-synthesis/Checks.md).

**Finite controls.** The replay runs [86's original checks](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/check.py) and an independent [control.py](control.py). The latter constructs two chorded cycles, checks the induced ends and retained-site rows and enumerates all $4096$ site masks. The $209$ independent masks have counts $1,12,48,80,56,12$ at sizes zero through five. Each of the four oriented triples occurs in eight masks. The control maximizes over independent subsets of the available original returns and separately checks the compatible returns with the specified special vertex. No finite-control output is a premise in Lean. Large iterated examples in 86 are structural checks only.

**Lean audit.** [Audit110](Audit110.lean) checks the signatures and prints the axioms of every public theorem plus the frame constructor. Compilation uses `-j2 -DwarningAsError=true`. Each module is replayed individually. A final `leanchecker -v --fresh All110` replays the aggregate with its imports. [Replay.txt](Replay.txt) contains the signatures, axiom reports and replay results. There are 47 new reports. `relabel_inverse` needs no axioms. The other 46 list only `propext`, `Classical.choice` and `Quot.sound`. No native decision procedure or solver premise is used. A failed or unfinished replay supplies no verification.
