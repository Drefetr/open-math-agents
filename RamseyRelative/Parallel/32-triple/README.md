# Paying three actual deletions with the old side induced

**Follow-up.** [TwoEdits.md](TwoEdits.md) resolves the one-edit question negatively. On a new family both signs gain exactly two even allowing one old change. Two old marked-edge erasures pay all three. The construction and controls below give the inner copies used there.

**Original induced question.** Both sides can have maximum gain exactly two, for every good signing after a genuine three-step walk. On the first family below this obstruction disappears on erasing **one** old marked edge. In particular this is no obstruction to the unrestricted order comparison.

More generally, for any integers $d\ge1$ and $g\ge0$ there is a finite noncolourable K₄-free host of exact safe cap $C\ge4$ with the following properties.

* Every route following the two adaptive trials below stops after exactly $d$ deletions, with the same remainder $F$, of order $N$. Even an arbitrary deletion set of size at most $d$ making the marked graph colourable must be this one.
* In **every** good signing on $F$, **each** side has independence $C$ and maximum induced extension gain exactly $g$. The lower bound can use the same $g$ mutually nonadjacent vertices on both signs. The upper bound allows every new neighbourhood and every new edge.
* On either sign $N+d$ is achievable at cap $C$ by changing at most one old pair. Thus for $g<d$ the minimum number of old changes is one. In particular $g=0$ blocks even the first unchanged-side step.

There is a positive range. [Small.md](Small.md) proves the three-vertex conclusion whenever $N\le 2C-1$, even without the pair premise.

Here gain counts vertices adjoined to the whole side, with its edges **and nonedges** fixed. There are no designated orientations or boundary assumptions. We make no claim about longer walks making arbitrary live choices outside the adaptive rule. The results are paper proofs. [Controls](#7-controls-and-provenance) separate finite checks from the existence inputs.

## 1. Exact pair and triple rules

Fix one triangle-free $H$ of independence at most $C$, with $C\ge4$. Use **all** independent sets of the indicated sizes, including those not contained in a maximum. Write $\mathcal T_j(X)$ for the independent $(C-j)$-sets missing $X$. The possible rows are
$$
 \mathcal R=\{A\subseteq V(H): A\text{ independent},\quad \mathcal T_0(A)=\varnothing\}.
$$
Index rows by new vertices, allowing repetitions. An edge is legal individually iff the rows are disjoint. A pair $A,B$ forces an edge iff $\mathcal T_1(A\cup B)\ne\varnothing$. Thus a pair works iff it is disjoint or its union hits all $(C-1)$-sets.

For three rows reject any illegal forced edge or a triangle of forced edges. If any edge is forced, take just the forced edges and succeed. With none forced, take any one legal edge if one exists. Otherwise the union of all three must hit every $(C-2)$-set. Indeed a triangle with two old vertices tests row independence, one with one old vertex tests disjointness, and one with no old vertices tests the new edges. A violation with one or two new vertices gives exactly the single or pair tests. Any edge precludes simultaneous selection of all three. With no edges, the last test is exact. This proves the proposed test.

**All pairs in a failure.** Equivalently, fix any winning pair with its actual edge bit $e$ (try both permitted bits). For each $L\subseteq\{1,2\}$ independent in this two-vertex graph, let $A_1=A,A_2=B$ and
$$
 P_L=V(H)-\bigcup_{i\in L}A_i.
$$
A third vertex adjacent among the new vertices to exactly $L$ needs one independent subset of $P_L$ hitting all of the following sets, each intersected with $P_L$.

1. All $\mathcal T_0(\varnothing)$.
2. All $\mathcal T_1(A_i)$ for each $i\notin L$.
3. All $\mathcal T_2(A\cup B)$ if $e=0$ and $L=\varnothing$.

These are precisely the old parts of size-$C$ sets of the pair extension missing $L$. Thus in a failure **every** such list has no independent transversal, including when it has an empty demand. Every completed winning pair is itself blocked at $C$ in the sense of [Blocker §1](../../Traces/Blocker.md). In particular every vertex lies in a maximum, by avoiding its open neighbourhood. Two further filters are useful.

* For any disjoint winning pair $A,B$, the union of any two rows in $\mathcal R$ disjoint from $B$ misses a $(C-1)$-set, even for two copies of one row. Otherwise put $B$ at the centre of a path on three vertices. If a disjoint pair also hits all nears jointly, its union must contain an edge of $H$. Otherwise keep the pair edge and use the independent union as third row.
* For any winning nonedge $A,B$, every vertex outside $B$ is at distance at most two from $A$, and conversely. Otherwise replace $A$ by $A\cup\{q\}$ and $A\cup N_H(q)$ at a more distant $q\notin B$. Use no new edges. A near missing both replacements gains $q$ off $A$, and a lower trace missing all three gains $q$ off $A\cup B$. For an adjacent pair the same argument works when additionally $N_H(q)\cap B=\varnothing$, using $B$ adjacent to both replacements.

If $\alpha(H)\le C-1$, pad with $C-1-\alpha(H)$ disjoint edges and glue one more edge by [Live §1](../../Traces/Live.md). Explicitly match an endpoint $x$ of the last edge $xy$ to a maximum-set vertex $v$ of the padded block and join a fresh vertex to $y$ and the original open neighbourhood of $v$. Its row is independent. If this vertex is used, replace it by an unused member of $x,v$ after forgetting the matching edge. This gives cap $C$, adds at least three vertices and preserves the original induced copy, so surplus new vertices may be dropped.

## 2. A one-sided obstruction from five cycles

Keep ambient markings fixed before any deletion. Safety forbids bare edges (edges in no host triangle) and triangles. Each side keeps the bare edges and one sign of the remaining marked edges under a signing splitting every surviving triangle.

A block has seven independent classes of size three indexed cyclically from 0 to 6. Join consecutive classes completely. Designate one representative in each of classes $0,1,4$. Call the edge of the first two representatives the rung. Even after removing that edge the independence number is nine, and the only nine-sets are three full pairwise nonconsecutive classes. Indeed a set using both ends can use no other point of classes 0 and 1, no point of 2 or 6, and at most six in 3,4,5. Every other set was independent before erasure.

The intact block is blocked at nine. Complete the class support of any independent set to three independent classes, then translate by one. The translated triple is independent and misses the original support. A maximal independent support in a seven-cycle has size three since two closed neighbourhoods cover at most six points.

Make a group of five blocks in cyclic order. Join their class-0 representatives in a pentagon and do the same for class 1. Call these ten edges the tracks. An additional root $a$ sees the three designated representatives in every block. On old points the group is triangle-free. Its only triangles with $a$ use a rung or a track. The class-4 contacts are bare. The link consists of a pentagonal prism and isolated vertices, hence the cone is K₄-free.

Keep **all** ordinary block edges other than rungs bare in the final host. For safety a group contributes at most 45 by the bare count. If $a$ is chosen, equality would use full triples avoiding class 4. Every such triple uses exactly one of 0 and 1, since classes $2,3,5,6$ alone allow at most two. Consecutive choices cannot agree by the track triangles with $a$. This would two-colour a pentagon. Thus **the group together with its root has safe cap 45**.

For each $j=1,\ldots,d$ make a root $a_j$ and two such groups on distinct old points, sharing just $a_j$. Let $D=\{a_j\}$ and $Y_i$ be the union of the old groups of index $i=0,1$. Write
$$
 b=|Y_i|=105d,\qquad k=45d.
$$
Each $Y_i\cup D$ has safe cap $k$. Write $T_i^*$ for full classes $2,4,6$ in every block of $Y_i$. For every $y\in Y_i$ let $T_i(y)$ change just that block to classes $c,c+2,c+4\bmod 7$ for $y$ of class $c$. These are **host-independent** $k$-sets covering $Y_i$. No two track endpoints from different blocks occur in the same set.

In the desired signing, give the rungs of $Y_i$ sign $i$ and its tracks sign $1-i$. On side $i$, $Y_i$ induces exactly the disjoint union of the intact blocks. For **every** independent subset there is a disjoint independent $k$-set, by the translation rule in each block. This set need only be independent on this sign. The missing tracks are precisely the opposite-sign conflicts which obstruct adjoining the root in the ambient safety count.

## 3. A noncolourable host with a prescribed debt

**Forcing and seeds.** Use the two existence results proved in [DegreeThree/Forced §1](../../DegreeThree/Forced.md) and [its seed construction](../../DegreeThree/Examples.md#simultaneous-completion-and-liveness). They supply K₄-free equality and inequality senders with signal edges at endpoint distance at least four, and a finite vertex-minimal K₄-free noncolourable seed. Each sender admits both allowed assignments. Edges in no triangle can be discarded from these devices, since the constraints are unchanged. A signal belongs to a triangle, else its colour could be flipped freely.

Take one fresh reference edge. Attach a private sender from **each** rung and track to that edge to enforce §2, interpreting the reference as colour 0. The two signals are disjoint, with no host edges between their endpoints at attachment. Also attach $d+1$ separate copies of the seed at **each** $a_j$, identifying just that vertex with one vertex per copy. The copies make the claim about arbitrary deletion sets easy to check. These are the only intersections other than the displayed signals. No new triangle mixes pieces. A private sender vertex sees old vertices only on a single signal, and even those vertices induce just the signal edge. There is no K₄. On deletion of $D$ all surviving seed pieces are colourable, and the prescribed signal colours extend independently in the senders. Conversely every good terminal signing realises §2 up to one global inversion. Throughout we index signs by the reference.

**Two independent classes.** Include in $Z$ all vertices of the devices outside $Y_0,Y_1,D$, including the reference endpoints. In particular an edge from one of these vertices to $Y_i$ can only end at a rung endpoint. Add to $Z$ exactly $b$ disjoint auxiliary edges, initially isolated from everything else. Enumerate $Y_i$ as $y_{i,1},\ldots,y_{i,b}$ for each $i$. Later $Z$ also includes extra vertices adjacent just to their own root before the following operation.

Give every $z\in Z$ a private label, and take $g$ further **free labels**. The number of labels is $m=|Z|+g$. Put
$$
 U_i=\{u_{i,t}: t\text{ a label}\},\quad i=0,1.
$$
Each class is independent. Join the two classes completely except at equal labels. The rest of the neighbourhood of $u_{i,t}$ is as follows.

* If $t$ is private, join to its target $z_t$.
* Always join to the whole set $B_{i,t}\subset Y_{1-i}$. For either end of auxiliary edge $s$ use $T_{1-i}(y_{1-i,s})$. For every other label use $T_{1-i}^*$.

All these new edges are bare. In fact the target misses the prescribed set, since only the auxiliary ends receive nondefault prescriptions, and adjacent opposite-class vertices have disjoint targets and disjoint prescribed sets. There is no edge from $U_i$ to $Y_i$ or to $D$. Neither a private label nor a free one gives a new marking on an old edge.

**Scores.** Let $h$ count the vertices constructed so far, including both classes. Now for each $a_j$ add $10h$ private vertices in $Z$ seeing $a_j$, with their two class vertices per label and all the incidences prescribed above. Recompute $m$ with these additions. Each new root contact is bare. A default set uses no rung or track endpoints and its vertices are in **no** triangle. Thus the extra class vertices do not increase any other potentially live vertex's degree. The added vertices have no marked edges.

### Cap and bookkeeping

Set $C=m+k$. Suppose an ambient-safe selection uses only class $U_i$ among the two classes. Its part in $Y_i\cup D$ costs at most $k$ by §2. Its remaining part satisfies
$$
 |U_i\text{ chosen}|+|Z\text{ chosen}|+|Y_{1-i}\text{ chosen}|+
       \#\{\text{free labels missing in }U_i\}\le m.                 \tag{1}
$$
Indeed each selected target consumes its missing label. Each selected $y_{1-i,s}$ removes **both** labels of auxiliary edge $s$ and at most one can be consumed by its targets. These remaining charges are distinct. If both classes or neither occur, at most two class vertices occur, $Z$ contributes at most $|Z|-b$ by the auxiliary edges, and $Y_0,Y_1,D$ together contribute at most $2k$ by summing the two group bounds. Even allowing $g$ extra vertices this is at most $C$ since $b\ge k+2$. The set $U_i\cup T_i^*$ attains $C$ and is independent in the host. This proves the exact cap, also attained on both terminal sides.

### Live selection and stopping

Use [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean). A live vertex is in the support of an edge-minimal noncolourable marked subgraph in the current remainder. While a root survives a prefix of root deletions, it is live. Minimise inside one of its intact seed copies. The witness must use the root since removing that vertex makes the copy colourable. Even without the selection rule, any deletion set of at most $d$ vertices leaving one root would miss an entire one of its $d+1$ otherwise disjoint seed copies. Deleting all the roots succeeds by the terminal colouring above.

Write $M$ for marked degree into the live set, $B$ for bare degree into the current remainder. The first trial maximises $2M+4B$ and stops if this deletion gives colourability. After a failed trial the adaptive minimisation equivalently maximises $3M+2B$. Each surviving root has $B\ge10h$. Any other live point has $M,B\le h$ by the default-set observation. Hence both choices are roots. Until the last root, no deletion succeeds in the first trial and the adaptive step is nonterminal. The last root succeeds in the first trial. This also meets the witness floors $q=20,\ \beta=16$ from [Intrinsic20](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean), applicable to the entire K₄-free host. Ties between roots are immaterial. In particular $N=2b+|Z|+2m$, and the actual debt is $d$.

## 4. Exact gain and the price of editing

Fix either sign $i$. Every row $R\in\mathcal R$ meets $U_i$. Otherwise the disjoint maximum rule on $Y_i$ supplies $T$ missing $R$ there, and $U_i\cup T$ is a missed $C$-set. Take $u_{i,t}\in R$. Now $R$ misses $B_{i,t}$ by independence. It must meet $U_{1-i}$ by the top $U_{1-i}\cup B_{i,t}$. The complete cross edges except at equality imply
$$
             R\cap(U_0\cup U_1)=\{u_{0,t},u_{1,t}\}.
$$
In particular $R$ also misses $B_{1-i,t}$. Consider the actual near
$$
      P_{i,t}=(U_i-\{u_{i,t}\})\ \cup\ B_{1-i,t}.                 \tag{2}
$$
At a private label this near can take $z_t$, which the row cannot contain. The target misses the displayed set by construction. This would be a missed top. Thus $t$ is free.

**Every compatible pair uses distinct free labels.** Two occurrences of $t$ miss the same near (2) and would have to be adjacent, impossible since they share both class contacts. This proves the upper bound $g$ irrespective of the internal graph or any additional contacts. When $g=2$ it gives explicit witnesses for every third-row list in §1. A row meeting all tops must repeat an index. If it is adjacent to that index it violates the domain, and otherwise (2) survives as a demand it misses.

Conversely put one new vertex at each free label, with just those two contacts. These rows are independent. Use no edges between the new vertices. For an independent set its old part is ambient-safe. In (1) every selected new vertex pays from a distinct missing free label. The other case has the stated $g$ spare places. This proves exactness, even with identical choices on both sides.

**One old erasure for any debt.** In $Y_i$ erase one rung in a chosen block. In $Y_{1-i}$ choose one block too, where the rung is already absent on this sign. In **each** of $Y_0,Y_1$ use $d-1$ further distinct blocks indexed $1,\ldots,d-1$ and choose their class-4 representatives $q_j$ locally. Add $d$ mutually nonadjacent vertices. For row $\ell$ ($1\le\ell\le d$) include, in each of the two systems,

* the three representatives $0,1,4$ in the chosen block,
* in each further block $j$, the entire classes 3 and 5 if $j=\ell$, and just $q_j$ otherwise.

These rows are independent. The only track vertices in a row in each system are in its one chosen block, and the rung there is absent. No sender points are used. For $r>0$ selected new vertices, each system loses one unit in the chosen block by the full-triple description. If $r\ge2$, for each selected index $j<d$ the corresponding further block loses its closed neighbourhood of $q_j$ **within the block**. The remaining set there can gain $q_j$, hence contributes at most eight. This gives at least $r$ units lost in each system, even using only the bare block graph for the counts. For $r=0$ the same block bounds give at most $k$ per system. Inequality (1) still holds directly from the retained class and auxiliary edges. With one class use the $k-r$ bound on its free system. With both or neither use $2(k-r)$. This proves the cap on the edited graph without assuming ambient safety. For $g<d$ the induced obstruction certifies optimality of the single changed pair.

All-sign forcing is useful here. If the senders alone are omitted, the particular signing still gives the obstruction. But one may put every rung on sign 1 and use sign 0, where the same construction needs no erasure. For the forced hosts, changing the signing cannot pay a missing unit. No numerical Ramsey gap enters either conclusion.

## 5. Variable debt without boundaries

Return to an arbitrary K₄-free host of safe cap $C$. Safety means no bare edge and no triangle, using ambient markings throughout. Fix the entire terminal signing and one side $H$. An independent set in $H$ is safe since it contains no bare edge and a surviving triangle cannot be monochromatic. Choose independent rows $A_x\subset F$ for $x\in D$ and a bipartition of $D$. Install **all** cross edges with disjoint endpoint rows in a graph $J$. This preserves triangle-freeness and is optimal with these choices of rows and partition. For each independent old $I$ put $L(I)=\{x:A_x\cap I=\varnothing\}$.

The exact cap condition for this bipartite construction is
$$
 \nu(J[L(I)])\ \ge\ |L(I)|+|I|-C \qquad\text{for every independent } I. \tag{3}
$$
Indeed the largest new set available has size $|L|-\nu$ by König's theorem. The matching may vary with $I$ but the installed graph cannot. This tests all new graphs on at most three vertices by varying the partition, since every triangle-free graph of that order is bipartite. For larger debt it is only a sufficient family.

Here is a recurrence retaining common choices. Start with $(\varnothing,\varnothing)$ as the empty list of rows and bits. From each state append any independent row and a side bit, adding all legal new cross edges. Retain the child iff (3) holds. The graph induced by an earlier prefix is unchanged, so pruning is exact, including with repeated rows. To implement the test retain a table of available masks
$$
 f(P,S)[L]=\max\{|I|:I\subseteq P\text{ independent},\quad S\setminus\bigcup_{v\in I}D_v=L\},
 \qquad D_v=\{x:v\in A_x\}.
$$
For $v\in P$ take the pointwise maximum of $f(P-v,S)$ and $1+f(P-N_H[v],S-D_v)$, with empty-domain table zero at $S$ and minus infinity elsewhere. Test $f(F,D)[L]+|L|-\nu(J[L])\le C$ for each finite entry. The recurrence can have exponentially many states. To include all triangle-free new graphs, branch instead on every independent subset of the previous new vertices with disjoint rows from the appended row, and replace $|L|-\nu$ by $\alpha(J[L])$. Here disjointness is required between each chosen neighbour’s row and the new row only.

### A sufficient condition from the actual deleted links

Let $P$ be the union of the old rows and **all** old neighbours of deleted vertices. It suffices to examine independent $T\subseteq P$ on the fixed sign. Form $L=L(T)$. For each $T$ put the following forbidden subsets on $L$.

* A singleton $x$ for a bare contact in $T$ or a link edge of $x$ inside $T$. Every such link edge has the opposite sign.
* A pair $x,y$ for a bare edge $xy$ or a triangle $xyz$ with $z\in T$.
* Each ambient triangle entirely in $L$.

Suppose that in $J[L]$ a matching can be chosen with **one endpoint per matched edge** marked for removal so that the marked endpoints hit every forbidden subset. This is a purely local sufficient condition, with no ranks on $F-P$. Equivalently, choose a hitting set $W$ of these conflicts with $|N_{J[L]}(S)-W|\ge |S|$ for every $S\subseteq W$, by Hall's theorem. For any independent $I$ with $I\cap P=T$, $I\cup(L-W)$ is ambient-safe, since the list accounts for every possible new violation. Therefore $|I|+|L|-|W|\le C$. The same matching discounts $|W|$ simultaneously in (3). One may also use a safe subset of **all** $D$ compatible with $T$ of size at least $|L|-\nu(J[L])$. Neither proof assumes that a selected independent set of the output is itself safe.

For example on three labels with one on the left, if the only active conflicts share a label, one available legal cross partner for that label suffices. In a failure of this local test of debt three, some trace has a conflict and either the conflicts have no common endpoint or all their common endpoints lack an available partner. The test may fail even for a successful extension when the old trace has spare capacity. This is why (3) keeps actual ranks. Take the better of two **completed** constructions if desired. Maximising separately per deleted vertex or choosing the sign per trace does not prove (3).

## 6. The live positive control and the remaining question

Use [Debt §§2–3](../24-synthesis/Debt.md) with $r=2,t=1$, $D_0=\{0\}$, empty $\Gamma$, $L_0=\{0\}, L_1=\{1\}$. Here $c=150+s,\ C=c+2$ with $s$ the full pre-deletion auxiliary size. We use the live version with the three copies of the pre-selector seed from [19 §4](https://github.com/Drefetr/open-math-agents/blob/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke/README.md) and the two neutral classes of [20, Examples §§1–4](https://github.com/Drefetr/open-math-agents/blob/ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb/RamseyRelative/Parallel/20-batch/Examples.md). The seed with its distinguished $a$ is noncolourable and becomes colourable off $a$. Only an intact seed contains a minimal witness, which must include its $a$. Each such $a$ has at least $10|D_*|$ bare contacts to the common auxiliary set $H_0$ while the other live vertices have two bare contacts and marked degree below $|D_*|$. Thus both trials in §3 pick distinguished roots, the first two steps cannot stop and the immediate-payment trial succeeds on the third step. This uses the original ambient markings.

The prescribed projected batch plus the designated restoration has optimum $C+1$ by Debt (1). Specifically take the planted $F_B$, remove the two planted contacts of block 0 and the $B$ neutral of free label 0, add $xzuw$ at block 0, $y$ at block 1 and the designated restoration. This has $c-3+4+1+1=C+1$ points. All relevant cross edges are barred by shared row contacts. In contrast one may use all three **bare rows**, no new edges and no old changes on either displayed side.

* Use $H_0\cup M_0\cup E^*\cup\{f\}$ for the designated label, and $H_0$ plus the respective pair of private neutrals for each other label. Each row is independent because its contacts are bare in the original host.
* With one represented neutral class, the two undesignated rows consume different missing private points, and the designated one consumes a missing free point. These charges are separate from those for surviving auxiliary and opposite-core points. In (6) of 20 the boundary allowances are $1+a_i$, and each remaining old boundary uses at most its allowance. This proves the cap even with all three new vertices. With both or neither class the exterior bound is $c-8$. The two old signed boundaries have matchings of size three each, so at most $c-8+6+3\le C$ points occur.

**Edit cost.** The present family needs one old change when $g<d$. The [two-copy construction](TwoEdits.md) needs exactly two even with a pair gain at debt three. Whether two always suffice under that premise remains open. The unrestricted $N+d$ comparison on arbitrary walks also remains open. In particular the parameter $g=0$ rules out a general induced first step, without ruling out comparisons on a smaller fixed exterior or after edits.

## 7. Controls and provenance

Source `research/rr-24-synthesis` refreshed at `11e151991283a453d6fa95bc38288f297f328b7a`, identical to the reference. The isolated checkout started at that commit. No prior `research/rr-32-triple` branch was present. The two earlier reports were read outside the checkout at the [pinned commits](../24-synthesis/Sources.json), 19 at `2564b22e1ba4a211bc38826645fd543697115336` and 20 at `ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb`. The control checks both imported Python files from 20 by Git blob ID.

**Proof status.** The universal construction, the small-order theorem and the live positive control are paper arguments using the cited existence and route results. The new proofs have no Lean compilation claim. No solver verdict is used. The finite tests omit the large forcing devices and do not establish liveness.

* [rows.py](rows.py) tests the pair and triple rules against direct graph enumeration. It checks every unordered tuple of individually admissible rows on the examples, every new edge subset, the projected lists for the first two rows and the best bipartite realisation. The four tight five-vertex types at cap four are stars with isolates. We also use a loose matching example. The larger complete bipartite examples include nonextendible near and lower traces. At debts four through six every cut for a specified tuple on a pentagon is checked against direct independence.
* [model.py](model.py) constructs the labelled finite core at $d=3,g=2$ with only the auxiliary pairs in $Z$. This colourable test has 2,527 vertices before deletion. [certificate.json](certificate.json) records the block map, free labels, rows and edits. [verify.py](verify.py) checks it without a row search. It enumerates the 3,137 intact and 3,208 rung-deleted independent sets, verifies the seven triples, disjoint partners and all 32 track words, then checks the ambient markings and every forced partner, replacement top and repeated-label near for both signs. The disjoint-top map and the forced intersections of §4 cover arbitrary rows. The pair has rows $\{1890,2522\}$ and $\{1891,2523\}$ with no new edge. To keep these and add the third, erase $0,3$ on sign 0 or $315,318$ on sign 1 and use $\{0,3,12,315,318,327\}$. Each system loses a unit when this row is selected. The first two still charge free labels.
* [debt.py](debt.py) uses the graph builder and rank recursion from 20 on a finite version of §6. It instantiates three 40-vertex systems of 19 through the first ten centres and twenty blockers, before the senders. It checks the ambient markings, the projected witness, bare rows of sizes 407, 402, 402, core ranks and all eight restoration subsets in each one-class case. Both signs give 683 for the lower witness and cap 682 for the induced gain of three.

Run at the repository root with standard-library Python (tested on 3.12.16). Only the last control needs the other commit. If it is absent locally, put the two pinned blobs in the external directory instead.

```bash
set -euo pipefail
here="$PWD/RamseyRelative/Parallel/32-triple"
other=ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb
tmp=$(mktemp -d)
for f in check.py cover.py; do
    git show "$other:RamseyRelative/Parallel/20-batch/$f" > "$tmp/$f"
done
{
    python3 -B "$here/rows.py"
    python3 -B "$here/verify.py"
    python3 -B "$here/debt.py" "$tmp"
} > "$tmp/results"
diff -u "$here/Checks.txt" "$tmp/results"
```

[Checks.txt](Checks.txt) contains the full expected transcript.
