# 79 · Returning several centres through a common tip transversal

**The proposed inequality holds.** At a minimum-marked first failure, for every marked $xy$ of any multiplicity,

$$
\boxed{\Delta_2(C)\le |B_x\cup B_y|+\tau(D_x)+\tau(D_y)+h-1.} \tag{1}
$$

Here $h$ hits **all** the records in §1. In fact $h$ is the genuine erasure transversal number **plus the number of tips with a thin spoke**. The latter charge can sometimes be absorbed by other deletions, but cannot simply be omitted.

The simultaneous version (§3) subtracts a matching at each returned vertex. On a four-cycle with two shared charged tips it can give $\Delta_4(C)+3\le\sum_s\omega_s$ even with arbitrarily many other tips. [Equality](Equality.md) gives the cover and lift restrictions, including a strict test by changing the graph on one common domain. [Examples](Examples.md) gives realizations and a counterexample to combining single-edge hits without testing joint defects. The unrestricted comparison remains open.

## 1. Setting and the exact cost of thin spokes

In a finite simple $K_4$-free graph a bare edge lies in no triangle, a thin edge in one, and a thick edge in at least two. Nonbare edges are marked. Safety forbids bare pairs and triangles. Use $S(G)$ for maximum safe size and $\rho(A)$ for the maximum on $A$ with the original markings. All induced or modified graphs use their **own** markings unless ambient safety is specified.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$ and $\Delta=\Delta_1$. At the least failing cap $C$, take order $M(C)+1$ and minimize the marked count at cap at most $C$. There is no secondary optimization. We use only the smaller-cap **order** implication $S(H)\le p<C\Rightarrow |H|\le M(p)$ for $K_4$-free $H$. The small-rank results in [77, Bridge §1](../77-synthesis/Bridge.md) give $C\ge11$, though the returns need only the indicated ranks. No signing, separator or consecutive five-point gap is assumed.

For marked $xy$ put $Z=N(x)\cap N(y)$. It is independent. Record $W\cap Z$ for every $(C+1)$-set $W$ with no original bare edge and all original triangles containing $xy$. Every such $W$ has a triangle by the cap, hence contains both ends and gives a nonempty record. Put

$$
 L=\{z\in Z:xz\text{ or }yz\text{ is thin}\}.
$$

Erasing $xy$ reduces marks, so there is an intrinsically safe $(C+1)$-set after erasure. These genuine witnesses are precisely the recorded sets missing $L$. Indeed all lost triangles used $xy$, and the only new bare edges are the thin spokes. In particular the genuine family is nonempty and all its tips have both spokes thick.

For each $z\in L$, erase a thin spoke instead. By minimality a new safe $(C+1)$-set exists. Its only old triangle is $xyz$, giving the singleton record $\{z\}$. This is the one-column case of [37, Incidence §3][inc]. Thus, writing $h_g$ for the minimum transversal size of the genuine records,

$$
 H\text{ hits all records}\ \Longleftrightarrow\
 L\subseteq H\ \text{and }H\setminus L\text{ hits the genuine records},
 \qquad h=|L|+h_g. \tag{2}
$$

In particular a minimum genuine hit works unconditionally as a full hit exactly when $L$ is empty. If all $k=|Z|$ tips occur in every genuine witness, then $L$ is empty and **every** singleton works. If only a prescribed nonempty subset $K$ is compulsory in genuine witnesses, every singleton from $K$ works for the full family precisely when $L$ is empty. Merely knowing $h=1$ says the intersection is nonempty. It need not be all of $Z$.

## 2. Two endpoints

Let $B_s$ be the original bare neighbours of $s$. In the link at $s$ let $D_s$ consist of the opposite edges $ab$ with a second triangle witness besides $s$. Isolates do not affect the vertex cover number $\tau$. Write $\omega_s=|B_s|+\tau(D_s)$. Here $B=B_x\cup B_y$ is a disjoint union and each bare contact misses the other endpoint, since any common neighbour is a tip.

Choose **any** full hit $H\subseteq Z$. Delete $\{x,y\}\cup B\cup H$ to obtain $P$. Choose minimum covers $F_s$ of $D_s[P]$ for $s=x,y$ on this same domain. Write $R=P\setminus(F_x\cup F_y)$.

* Intersect $H$ with a genuine witness. For a resulting tip $z$, the edge $yz$ belongs to $D_x$ and $xz$ belongs to $D_y$. Both ends of each edge have been deleted. Restricting any full cover to $P$ therefore loses at least one point per side. Thus $|F_s|\le\tau(D_s)-1$.
* If $G[R]$ has a safe set of size at least $C-1$, take exactly $C-1$ of its points as $U$. Intrinsic safety implies ambient safety. In $W=U+x+y$ there is no old bare edge. A triangle through just $s$ would use an edge of $U$ supported **inside $R$**, in addition to its support $s$. That edge belongs to $D_s[P]$ and is covered, impossible. In particular an edge with sole support $s$ cannot be selected. All old triangles in $W$ would have to use $xy$. This gives a record missing $H$, impossible.

Consequently $S(G[R])\le C-2$. Counting and applying smaller-cap comparison gives

$$
 \Delta_2(C)\le 1+|B|+|H|+|F_x\cup F_y|
 \le |B|+\tau(D_x)+\tau(D_y)+|H|-1 .
$$

Minimize over $H$ for (1). Any extra cover loss or overlap improves the last bound. More generally, for **any** full covers $A_x,A_y$ one can charge their union on $P$ instead. A hit may thus be paid partly by vertices already needed for the links.

**Exact domain-specific exception to (2).** Suppose only genuine records were hit, with the same link and bare deletions. The return works on this particular $R$ if and only if there is no missed nongenuine $W$ with $W-\{x,y\}\subseteq R$ and every edge of that exterior supported in $R$. The forward obstruction is an intrinsic $(C-1)$-set there, since the exterior contains no triangle. The reverse follows from the preceding return proof. Removing all of $L$ elsewhere suffices. Even a raw missed witness need not survive fresh marking on $R$.

**Comparison.** At a failure $\Delta_2(C)\ge8$ by the four-point step twice. Thus $\omega_x+\omega_y+h\ge9$. In the singleton case equality in (1) also requires
$\Delta(C)\le\omega_s\le\Delta(C-1)$ on each side, by [37 §6][r37] at a single vertex. In particular $\Delta(C-1)<\Delta(C)$ excludes equality. For sharper tests with the same numerical costs see [Equality §§1–4](Equality.md).

## 3. A joint inequality with overlapping charges

Let $S$ be any nonempty ambient-safe set of $j\le C$ centres. The interesting case is connected $G[S]$. Let $B=\bigcup_{s\in S} B_s$ and let $Z$ now consist of all exterior points completing an edge of $S$. For every $(C+1)$-set $W\supseteq S$ without original bare pairs, in which **each** triangle has two vertices in $S$, record $W\cap Z$. These are nonempty when present. They can include defects on several edges at once. Choose a hit $H\subseteq Z\setminus B$, possibly empty if there are no records. Extra charged points are allowed. Set

$$
 P=V\setminus(S\cup B\cup H),\quad
 J=\bigcup_{s\in S}D_s[P],\qquad
 m_s=\nu\big(D_s[V\setminus P]\big),
$$

where $\nu$ denotes maximum matching size. The following also holds with any exhibited matching sizes in place of $m_s$.

$$
\boxed{\begin{aligned}
 \Delta_j(C)&\le j-1+|B|+|H|+\tau(J)\\
 &\le |B|+\sum_{s\in S}\tau(D_s)+j-1+|H|-\sum_{s\in S}m_s .
\end{aligned}} \tag{3}
$$

**Proof.** Delete one minimum cover of $J$ from $P$. An intrinsic safe $(C+1-j)$-set in the remainder could return $S$ without an old bare pair or a triangle through exactly one centre, by the support argument of §2. As $S$ is safe, this would be one of the joint records, missed by $H$. Thus the remaining induced graph has cap at most $C-j$. Count as before. For each $s$ a full cover must spend at least $m_s$ distinct points outside $P$. Its restriction covers $D_s[P]$, and the union of the restricted covers covers $J$. Different centres may use the same deleted labels in their matchings. This proves both lines.

One may sharpen the first line by replacing $\tau(J)$ by the minimum number of points meeting every triangle of $G[P]$ containing an edge of $J$. Indeed no such edge retains any support in the remainder. This is the support test of [37 §6][r37] on the **smaller deletion** $B\cup H$ in place of $B\cup Z$. The lift claims in [Equality](Equality.md) use actual link covers.

### Connected incidence test

Assign some edges $st$ of a connected $G[S]$ one label $z\in H\cap N(s)\cap N(t)$ each, with both $sz,tz$ thick. An edge receives at most one label. Join each label to both endpoints of every edge assigned to it, counting each incidence once, in a bipartite graph $I$ on $S\sqcup H$. If $I$ is connected, then

$$
 \Delta_j(C)+(|E(I)|-j-|H|+1)
       +\sum_s |B_s|-|B|\ \le\ \sum_s\omega_s. \tag{4}
$$

For each incidence $sz$ choose one assigned edge $st$ witnessing it. The opposite edges $tz$ are in $D_s$ and form a matching there, since different labels use different $t$ at $s$. Thus $\sum m_s\ge |E(I)|$. Connectivity makes the parenthesized saving nonnegative. No hypothesis about labels of a single-edge witness replaces the joint hit.

* For a star with independent leaves $Y$, a hit meeting every leaf's tip set and matched into distinct leaves, all incident spokes to the charged tips thick, gives (4). Assign each matched leaf its match, and the rest any incident charged tip. This includes the charged sets of [61, Double §2][dbl]. In its tree case the one omitted tip can support only one nonprivate triangle. More generally the same proof works if all surviving defects would lie on **one** internal edge and the remaining charge hits every single-edge record there. If other edges can be defective simultaneously one needs the joint test.
* Suppose $S$ induces a four-cycle, and two vertices of $Z\setminus B$ adjacent on thick spokes to every centre jointly hit all records. Colour the four cycle edges alternately by these two labels. Then $I=K_{4,2}$, saving **three**. Since $C-4\ge7$, the two-block bound with $M(4)\ge13$ gives $\Delta_4(C)\ge18$. Hence $\sum_s\omega_s\ge21+\sum_s |B_s|-|B|$. Four costs of five are impossible here. This works with arbitrarily many further tips and with defects on all four edges in one set. [Examples §§2–3](Examples.md) show why this is a genuine extension of the deletion test.
* If $G[S]$ has only thin edges, taking every tip outside $B$ gives the incidences of [37 §6 (8)][r37], counting also tips in $B$ in the matchings of (3). Each thin edge has thick opposite spokes by the genuine witness test. Distinct roots at $s$ use distinct thin neighbours. Thus (3) recovers the extra $|B\cap Z|$ saving as well.

For the small input $M(4)\ge13$, use the graph on residues modulo 13 with differences $\pm1,\pm5$. The connection set is sum-free. Five independent points would have five cyclic gaps at least two summing to 13. Either a gap is five, or a three is next to a two, both forbidden.

## 4. Scope and hand-off to 94

[Equality](Equality.md) and [Examples](Examples.md) are paper arguments. For $h=1$ let $K$ be the intersection of all records. If $|K|\ge2$, at equality either one common graph of order $M(C-2)+1$ forces all of $K$ in every intrinsic $(C-1)$-set, or an optimal deletion can put all tips on one side of a **fixed** order-$M(C-2)$ remainder. These tests may both apply. Each optimal deletion has the lift restrictions for each endpoint in Equality §2. A single common graph allowing the two-tip separation in §3 makes (1) strict.

**First unresolved step.** In the common graph case, there is no proof that some pair of compulsory tips can always be separated while preserving the old prohibitions. In the fixed remainder case the forced intrinsic lifts may use different tops. Rigidity and criticality alone allow large compulsory families. Nor do we force a suitably cheap connected set $S$ in every first failure.

**For 94.** Keep the joint records, the original link covers and the intrinsic remainder together. Apply (3) with extra charged points when the same labels save several matchings. At singleton equality try the two-tip separation on each common graph, or test the compulsory opposite edges of each lift for partial signings on the indicated one-point enlargement. No labels are transferred by smaller-cap comparison.

## 5. Verification and provenance

[Tips79.lean](Tips79.lean) imports only Std. In `Erdos151.RamseyRelative.Tips79`, `return_record` is the reusable multi-centre lemma. For intrinsically safe $U$ supported in a domain off $S$, with no bare contacts and avoiding the indicated thick link covers, $S\cup U$ is a record before imposing its cardinality. `genuine` and `saved_edges` handle the actual erasure. `save` proves the cover restriction bound. `pair_bound` proves (1) in additive form for arbitrary full covers and any full hit. Instantiate its list with a duplicate-free enumeration and $p=C-2$. It takes the order, smaller-cap existence on larger induced domains, a genuine witness, the two-point count, hits and optimizing covers as explicit inputs. Their existence from first-failure hypotheses, the identification of the order function with Ramsey numbers, the equality analysis and the family counting are paper steps.

Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) checked the file. The reports use at most `propext`, `Classical.choice` and `Quot.sound`. [check.py](check.py) is a separate Python regression test. It checks the listed graphs by two direct methods and supplies no premise to Lean. From repository root run

~~~bash
s=RamseyRelative/Parallel/79-tips
python3 -B "$s/check.py"
lean -DwarningAsError=true "$s/Tips79.lean"
~~~

The refreshed `research/rr-77-synthesis` and the isolated base both gave `2769369847204c86047042aa5c5c99864268f210`. No later source change was used. The assigned branch `research/rr-79-tips` was absent on inspection. Only `RamseyRelative/Parallel/79-tips/` is added. Source [77 README](../77-synthesis/README.md), [Bridge](../77-synthesis/Bridge.md) and [Checks](../77-synthesis/Checks.md) matched the pinned copies. Earlier papers read at their own commits are [37 report][r37], [Incidence][inc], [Obstruction][o37], [61 report][r61], [Double][dbl], [Obstruction][o61], [64 Pair][pair] and [Wheel][wheel].

~~~bash
base=2769369847204c86047042aa5c5c99864268f210
git fetch --no-tags origin research/rr-79-tips
tip=$(git rev-parse FETCH_HEAD)
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
~~~

[r37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[inc]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[o37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md
[r61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/README.md
[dbl]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Double.md
[o61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Obstruction.md
[pair]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Pair.md
[wheel]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Wheel.md
