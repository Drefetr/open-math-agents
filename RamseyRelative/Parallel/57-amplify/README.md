# Exact and unbounded cost of the third vertex

**Follow-up theorem.** [Exact](Exact.md) modifies family II to realise every price $h+1$ for $h\ge1$. The pair is nonadjacent and the optimal repair preserves both rows and their nonedge. The same $h+1$ bare erasures work on both sides of every terminal signing after every adaptive execution. All three new sites can be independent. The lower bound covers all old-pair changes and all choices of the new graph. [Centres](Centres.md) proves the new geometric input and includes the two exact arithmetic checks. The original families and their separate bounds follow below.

## Original families

An old pair is charged once when its final adjacency differs from the starting side. There is **no absolute budget** for gaining three sites, even when the free pair must be nonadjacent.

**Paper theorem.** For every integer $h\ge1$ there are two families of finite K₄-free noncolourable hosts. In both families every adaptive execution deletes exactly the three prescribed mutually nonadjacent roots and stops. Each root has the full minimal ten-clause link on two pentagons and no other marked neighbours. The following assertions hold on **both sides of every good terminal signing**.

* In family I there is an unedited adjacent pair. At distance at most $h$ every feasible pair must be adjacent.
* In family II there is an unedited **nonadjacent** pair. At distance at most $h$ every feasible pair must be nonadjacent.
* In each family the price of a triple lies in $[h+1,u]$. In each host the same unedited pair works for all terminal signings and sides, and the upper repair preserves it, including its edge status. Here
$$
 d=4000(h+1),\quad t=3d-1,\quad n=3t+1,\quad
 r=\sum_{j=0}^t{n\choose j},\quad u=r-{n-1\choose 2t+1}.
$$

The exact safe cap is $C=2rm$ for every sufficiently large integer $m$ at fixed $h$.

On the labels remaining after the three deletions, a good signing splits every surviving triangle. Each side keeps all bare edges and one sign of marked edges. The price is the minimum number of charged pairs on either side of that signing needed for a triangle-free extension with three new sites and independence at most $C$. Every insertion, erasure and mixture is allowed, with no intermediate cap condition. The three rows, their repetitions, their internal graph and the side may all be chosen afresh. The lower bounds also prohibit any larger gain by restriction.

The construction uses two coupled families of maximum supports of an irregular positive-weight graph. Some supports avoiding the distinguished point require just **one** private response at the shared core. They can avoid every small list of damaged labels. Supports through the point give a single global deficit of one in I and two in II. There is no additive deficit per component.

## 1. Two sufficient conditions

Write $K$ for the final old graph and $L$ for the graph of new sites with rows $A_i$. Triangle-freeness requires both graphs triangle-free, each row independent in $K$ and rows on adjacent sites disjoint. These conditions also suffice for triangle-freeness. Fixing the new part of an independent set gives the exact cap test
$$
 |I|+\alpha\left(K-\bigcup_{i\in I}A_i\right)\le C
 \qquad(I\text{ independent in }L).
$$
In particular $I=\varnothing$ requires $\alpha(K)\le C$. Call an independent $C$-set of $K$ a top and an independent row meeting every top a candidate. Every site needs one.

**Amplification lemma.** Suppose for every allowed $K$ satisfying both old tests one of the following holds.

1. Any two candidates miss a common independent $(C-1)$-set.
2. Any two candidates intersect, and any three miss a common independent $(C-2)$-set.

Quantify on the same $K$, including repetitions. In case 1 every two sites must be adjacent, forcing a triangle at three. In case 2 no two can be adjacent, so the missed set with three sites exceeds the cap. This uses no assumption that a smaller independent set extends to a maximum. Attainment of a pair is a separate claim.

## 2. Inputs and class sizes

[Geometry](Geometry.md) proves all facts about the indices. In brief, join nonzero cube points at Hamming distance at least $2t+1$. Let $S$ consist of the labels of cardinality at least $2t+1$, with boundary $H$ of labels of cardinality exactly $2t+1$ and high part $S^+=S\setminus H$. Split zero into points $a,b$, each seeing $H$ and its assigned part of $S^+$. The resulting graph $J$ has index weights $\lambda_a=\lambda_b=1$ and $\lambda_j=2$ otherwise. Maximum independent weight is $2r$. The supports $\mathcal A$ are balls avoiding zero, $\mathcal B$ are balls through zero with both split points substituted. In particular $\mathcal B$ avoids $S$.

Use the set $T\subset S$ and the distinguished subfamily $\mathcal P\subset\mathcal A$ from Geometry §3. All $\mathcal A$ meet $T$. Each member of $\mathcal P$ meets $S$ only on $H$ and meets $T$ just once. To see how this forces many simultaneous choices, note the following property proved there. For any list of at most $8h$ nonempty cube labels (excluding $a,b$) some member of $\mathcal P$ misses them all, and some member of $\mathcal B$ misses them all.

Build [one core](Core.md) $Q$ with nonroots $M$. At each $i\in T$ use a private copy $Y_i$ with the same core and odd private bound $k$. Write $Y_i=\varnothing$ for $i\in S\setminus T$. Give each vertex of $Q$ exactly $h$ separate markers seeing that vertex, forming an independent set $W$ of size $w=h|Q|$. Its role is to bound the contribution of the entire core on a support through zero.

Set $\delta=1$ in I and $\delta=2$ in II. Use independent classes $U_j$, joined completely precisely along $J$. The split classes have sizes
$$
 |U_a|=m-w-\delta,\qquad |U_b|=m.
$$
At all other indices, except the boundary in II, use
$$
 |U_j|=2m-k\,\mathbf1_{j\in T}.
$$
Call all these classes large. The following replacement is only for family II.

* For $i\in H$ take a singleton $U_i$ if $i\in T$ and an empty $U_i$ otherwise. Append to $Y_i$ a disjoint collection of $l_i$ five-cycles, where
$$
 2l_i=2m-|U_i|-k\,\mathbf1_{i\in T}.
$$

The right hand side is even by choice of $k$. Write $V_i$ for the full private part in either family, with $V_i=Y_i$ wherever there are no cycles. There are no edges between private parts.

Thus at each $i\in S$ the class size plus private bound is exactly $2m$. In a represented private part use a **cover** consisting of one private $k$-set from Core §2 if present and an independent pair per cycle. It has size $2m-|U_i|$. Such covers are host-independent. Each private point occurs in a cover. On an intact private part a disjoint response to a candidate is given by Core §2 together with independent pairs avoiding that row on each cycle. In a five-cycle an independent pair has a disjoint independent pair, and every smaller independent set extends to a pair.

**Contacts.** Every $U_s$ with $s\in S$ sees all of $W$. For every class point in $U_j$ and each $i\in S\cap N_J(j)$ prescribe one cover in $V_i$ as its contacts there. In II each point of $W$ also sees one prescribed independent pair per cycle everywhere, with no contacts in the $Y_i$. These are all edges. In I repeat every tuple of cover choices in each class at least $D+2h+10$ times, where $D$ is the fixed total order off the classes. Increase $m$ as needed and use repetitions for surplus. In II use [the simultaneous prescriptions](Independent.md#1-prescriptions).

The host is K₄-free. All edges outside the core are bare. Two adjacent indices cannot see the same private part by triangle-freeness of $J$. The classes seeing $W$ are mutually anticomplete and see no private part. A marker's cycle contacts are independent and miss its assigned core vertex. Individual cover contacts are independent, with no class-to-core edges. These observations and Core §2 exhaust the possible new triangles. [Core §3](Core.md#3-liveness-and-scores) verifies noncolourability, all actual choices and stopping. A safe set avoids triangles and bare edges. Every independent set on a terminal side is ambient-safe since each surviving triangle is split and all surviving bare edges occur.

## 3. Cap and attainment

In I any safe selection of size at least $C-3$ represents a maximum support, since $(2r-1)m+D<C-3$ for large $m$. At most $D+3$ class points on that support are omitted. Every $i\in S$ off the support has a neighbour on it by maximality. Repetition then excludes its whole private part. Write $b'$ for total class omissions on the support.

* For $\mathcal A$, $W$ is excluded. At least one core layer occurs. Sum its and all other represented layer bounds, counting the common core at least once. The total is at most $C-b'$.
* For $\mathcal B$, all private parts are excluded. Match each core vertex to a different marker, bounding $Q\cup W$ by $w$. The total is at most $C-\delta-b'$.

All represented classes and private covers on any $\mathcal A$ support give a host-independent $C$-set. In I take two disjoint rows each using one point of every $U_s$, $s\in S$, and join their sites. Both hit every top and are independent. This checks the unedited pair.

In II use **two independent sites**. Each row takes every boundary singleton, one point of every high class $U_s$ for $s\in S^+$ (different for the two rows), and an independent pair in every cycle, disjoint from the other row's pair there. The rank proof in [Independent §§2–4](Independent.md) handles partially occupied classes and all private points. It proves exact cap by the same host-independent attainment, and verifies every rank for this pair. In particular it deals with points of unrepresented classes that can coexist with large parts of a boundary support.

## 4. What arbitrary edits can do

Fix any signing, either side and a single final $K$ at distance at most $h$. Assume $K$ triangle-free and $\alpha(K)\le C$. Inserting a nonedge with $h$ distinct old common neighbours requires at least $h$ other edits, one erasure per edge-disjoint two-edge path. The following nonedges are therefore protected.

* Within and between classes of a support use common neighbouring classes. For two nonzero indices use Geometry §2, choosing a nonzero common neighbour. A split point with a low index, or with either split point, can use the boundary. In II, whenever a needed common neighbour is a boundary index, use common prescribed cycle neighbours there instead of its class.
* Between a class on a support and $V_i$ for $i$ on that support, use a common nonzero neighbour outside $S$ of the class index and $i$, prescribing the private point. The same argument protects any two points in distinct private parts via simultaneous prescriptions. It works even for high indices assigned to opposite split points.
* Within $W$ and between $W$ and a class of a $\mathcal B$ support use common boundary neighbours, with the same cycle rule in II. Between a class indexed in $S$ and any point of $M$ use its $h$ markers.
* An absent rim edge has $h$ opposite centres on the chosen side.

All uses of cycle or joint cover incidence in II follow from Independent §1. No protection of arbitrary pairs **within** one private part is presumed.

Let $D_1\subseteq S$ record each toggle within $V_i$ or from there to $M$, by its index $i$. Let $Z$ record each insertion from $U_j$ to $M$, by $j$. Thus $Z$ avoids $S$. These disjoint types give $|D_1|+|Z|\le h$ even with many insertions.

**A present rim cannot be erased.** If $xy$ is erased choose a distinguished support avoiding $D_1\cup Z$, ignoring split points which are never on it. Use all its classes, the $k+1$ witness in its sole core layer, and arbitrary independent pairs on any represented cycles. Of $h$ opposite centres some $z$ has neither leg to $x,y$ inserted, as at most $h-1$ insertions remain. The only other pairs internal to $M$ used here would be among $x,y,z$ themselves. The protections and avoidance give an independent $(C+1)$-set. This contradiction verifies the link hypothesis for every intact response, separately from any argument about rows.

## 5. Force the rows on the same old graph

For a candidate row $A$ let $R$ be the indices of its actual class contacts. Enlarge $R$ to $X$ by adjoining each $i\in S\setminus R$ for which **every** $j\in R\cap N_J(i)$ suffered some erasure between $U_j$ and $V_i$. An empty list qualifies.

Each index edge in $E(J[X])$ costs a distinct erasure. Inside $R$ use independence, and for added indices use the defining erasure. Added indices are mutually nonadjacent. The union of these edge sets for any number of rows costs at most $h$, since each such erasure has just one index pair. These charges use neither $D_1,Z$ nor edges at $W$.

**Every $X$ hits $\mathcal A$.** Suppose a support misses $X$. Take its entire classes. For each represented $i\in S$ there is a neighbouring $j\in R$ with no erasure to $V_i$. Choose a row point of $U_j$. Its prescribed cover in $V_i$ misses the row and remains independent since it is still in that point's neighbourhood in $K$. This includes the empty cover. The protections across parts and to represented classes now give a missed independent $C$-set.

Write $O_X=X\setminus(S\cup\{a,b\})$. For each $x\in O_X$ its neighbourhood $B(\bar x)$ is unchanged by splitting and is a member of $\mathcal A$. Thus it has a neighbour in $X$, giving
$$
 |O_X|\le 2|E(J[X])|\le 2h.
$$
Neither split point belongs to $X$. Otherwise $|X\cap H|\le h$ by its edges to the whole boundary. A distinguished support avoiding $O_X\cup(X\cap H)$ would then miss $X$, since it contains no high index. This also defeats the attack by two arbitrary class hits as leaves of a path. Even for arbitrary $\mathcal A$-hits with at most $h$ induced edges each, the same argument excludes split points and bounds their outsiders. The two hits together miss a $\mathcal B$ support by avoidance. The proof below additionally deals with contacts off the classes.

**Many genuine boundary contacts.** For any list $F$ of at most $4h$ nonempty cube labels choose a distinguished support avoiding
$$
 F\cup O_X\cup D_1\cup (Z\setminus\{a,b\}).
$$
It must contain an actual class contact of $A$ on the boundary. Otherwise it misses $R$. Use all its classes, the disjoint response in its single intact core layer and independent pairs avoiding the row in each represented cycle. This gives a missed independent $C$-set. Indeed each represented private part is intact internally and to $M$, the classes avoid $Z$, the only possible two core points together form an absent rim, and all other necessary cross pairs are protected. This works **for every** such avoiding support. In particular $|R\cap H|>4h$. The row misses $W$, since a contact there would require more than $h$ separate erasures to those classes. These counts never charge an edit twice. The joint damage bound gives at most $4h+2h+h=7h$ labels in the list.

**I.** Take any two candidates. Their at most $4h$ outsider indices admit a common missed $\mathcal B$ support. Its classes with all of $W$ are protected and independent of size $C-1$, and avoid both rows. Apply case 1 of the lemma.

**II.** For two candidates take one distinguished support avoiding both outsider lists and the common damage $D_1,Z$ off the split points, at most $5h$ labels. The preceding response forces both to contact its unique boundary singleton, so they intersect. For any three, avoid the at most $6h$ outsider indices by one $\mathcal B$ support. Its classes and $W$ give a protected independent $(C-2)$-set missing all three. Apply case 2. This proof allows rows to concentrate on completely different parts of the graph and uses the same global deficit only once.

## 6. A finite repair retaining the pair

Use Geometry §4. Choose one fresh representative of each class on $P_*$, avoiding the two old rows, erase precisely the $u$ star edges among them, and give the third site this row with no edges to the pair. These are bare erasures. Triangle-freeness follows from row independence and the already checked pair.

In I, if an old selection contains both ends of an erasure, put aside all representatives. No remaining centre-class point or point of a class adjacent to the centre occurs, by the selected leaf and centre respectively. The remaining class indices can be augmented by the centre and so have weight at most $2r-2$. Even adding $D+|P_*|+3$ points leaves strict slack for large $m$. Otherwise use §3. On $\mathcal A$ each selected site costs a different class omission, since all rows hit the represented classes and are disjoint. On $\mathcal B$ the unit of slack pays for at most one of the joined pair and the third forces an omission. This verifies every independent new part, including the empty part, on the final graph.

In II [Independent §4](Independent.md#4-all-ranks-and-the-upper-star) verifies the very same star. In particular both endpoints of an erasure cannot occur in a selection of relevant size. For the full $r$-edge version in I simply include the boundary leaves too. The damaged-star count is unchanged with $r+1$ representatives.

## 7. Scope, provenance and hand-off

Use **both** families in synthesis. The common-near argument by itself is incompatible with a successful nonadjacent pair. In II the repeated compulsory singleton forbids adjacency, and the five-cycles pay the simultaneous rank when both sites are used. The witnesses are coupled across the entire support system. A row cannot focus on one factor of a disjoint union.

[Transfer](Transfer.md) checks the separate relaxed projection implication from Eight, including the insertion sum, and gives the obstruction to amplification by merely changing multiplicities of a fixed quotient. The new families instead change the support system and the indices with core layers. The bounds for the two original families are intervals. The modified family in [Exact](Exact.md) has matching bounds. The star itself gives a full-order comparison on these examples. The first remaining comparison question is whether the three-root, full-link and unedited-pair hypotheses alone always permit a triangle-free graph of the full order and cap under **unrestricted** rewiring. The price result gives no failure of the Ramsey-relative bridge or of any numerical endpoint.

These are paper proofs. No finite search, solver answer, quantitative endpoint or new Lean theorem is used. The probability arguments prove existence for all sufficiently large parameters. No table, random seed, timeout or negative computation enters the result. The existing walk definitions are used mathematically. The new implications have not been kernel-checked.

The refreshed source was [research/rr-48-synthesis at ef91ca1297a9101534ebece183f110f9645d2282](https://github.com/Drefetr/open-math-agents/tree/ef91ca1297a9101534ebece183f110f9645d2282), identical to the reference, with no intervening changes. The assigned branch was absent and was created at that SHA. Git HTTPS certificate validation failed in the scratch environment. The GitHub connector supplied an isolated branch and a temporary pinned source snapshot. No other reports were merged. Read [48](../48-synthesis/README.md), [Eight](../48-synthesis/Eight.md), Forced §1 and Trace19 at this base. Earlier inputs were read separately at these pins.

| Input | Sections | Use |
|---|---|---|
| [31](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) | 2–4 | Selector and disjoint response |
| [41](https://github.com/Drefetr/open-math-agents/blob/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third/README.md) | 2–6 | Projection and simultaneous near |
| [42](https://github.com/Drefetr/open-math-agents/blob/b977a2328d2517c5e5c26a9364b3577724e7eb33/RamseyRelative/Parallel/42-resistance/README.md) | 2–7 | Grouped markers and nonadjacent pairs |
| [43](https://github.com/Drefetr/open-math-agents/blob/4c07b64aa2b3f0b05aafe5ab630c614d38f8db34/RamseyRelative/Parallel/43-layers/README.md) | 2–5 | Two-erasure escapes with free labels |
| [44](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/README.md) | 1 | Common reference and private senders |

For a source audit from the repository root with the published objects fetched, run the following read-only checks. The exact-price follow-up starts from the verified first commit [14250e3054a6c5fa73b8be29705905fa39a0e2b0](https://github.com/Drefetr/open-math-agents/commit/14250e3054a6c5fa73b8be29705905fa39a0e2b0). The expected result is a linear two-commit history from the stated synthesis base, only additions in this directory in the aggregate diff and no whitespace errors. These are ordinary Git checks with no special resource requirements.

~~~bash
base=ef91ca1297a9101534ebece183f110f9645d2282
tip=origin/research/rr-57-amplify
git rev-list --parents "$base..$tip"
git diff --name-status "$base" "$tip"
git diff --check "$base" "$tip"
git diff "$base" "$tip"
~~~
