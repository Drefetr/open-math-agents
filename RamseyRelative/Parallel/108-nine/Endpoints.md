# 108 continued · Simultaneous endpoint hits and replacements

**The main new implication is uniform in the starting rank.** Let $J$ be triangle-free with $\alpha(J)\le q$. If an independent triple has at least two common neighbours and at most three vertices seeing at least two members, then
$$
                   M(q+2)\ge |J|+9.                                      \tag{5}
$$
There is also a seven-vertex test with no upper bound required on the number of shared neighbours. It works on an edge-critical graph of rank 11 on which **no orientation of any edge** has even one independent endpoint hit in the prescribed exterior. These are replacements for the hit requirement of [README §5](README.md). For a Ramsey gain take $J$ of order $M(q)$.

Throughout, $q\ge7$, neighbourhoods are open unless bracketed, and $m=M(q)$. Only in deductions about failure do we assume
$$
                    M(q+1)=m+4,\qquad M(q+2)=m+8.                          \tag{6}
$$
As in the README this is equivalent to failure of nine. Fix one rank-$q$ extremizer, for instance one with fewest edges. Under (6) all extremizers are critical for every edge, have diameter two and contain each nonedge in a top by README §3. All tests below use the **same graph**, with no change of extremizer between rows. No hypothesis at rank $2q+1$ is needed.

## 1. Which hits are possible?

Expose $cd$. Put $E=J-\{c,d\}$, $L=N(c)-\{d\}$, $B=N(d)-\{c\}$ and $T=E-(L\cup B)$. Write $\mathcal C,\mathcal D$ for the independent $(q-1)$-sets in $E-L,E-B$ respectively, and call their intersection the anchors. For independent $I\subseteq T$ let $N_L(I)$ be the points of $L$ seeing $I$.

**Exact trace test.** The traces of $\mathcal D$ on $T$ are exactly the independent $I$ with
$$
              |I|-|N_L(I)|=q-d(c).
$$
The completion is unique, by all of $L-N_L(I)$. Indeed these points and $I$ can all be taken with $d$, so the left side is bounded above by the right. Equality is necessary for a top and suffices. Interchange ends for $\mathcal C$. Thus an independent row hitting $\mathcal D$ inside $T$ must meet every equality trace. For $d(c)=q$ even the empty trace is present. For $d(c)=q-1$ under (6) every trace needs at least two points, since every point of $T$ has a neighbour in $L$ by diameter two. A two-point trace then consists exactly of two nonadjacent points with the same singleton contact in $L$.

**A single hit.** Suppose $H\subseteq T$ is independent and hits $\mathcal D$. Then $d(c)\le q-1$. On an extremizer also $d(d)\ge m-M(q-1)$, since adjoining one point on $H$ to $J-N[d]$ preserves cap $q-1$. For the two individual hits of README §5 both degrees must therefore lie in $[m-M(q-1),q-1]$.

In fact any square in $K=T-H$ gives (5) from this single hit. Take the three independent rows
$$
                     N(c),\qquad N(d),\qquad H\cup\{c\}.
$$
Each pair hits the tops. A top missing $N(c)$ contains $c$, one missing $N(d)$ contains $d$ and meets $H$. They cannot contain both ends. Missing all three puts the old selection in $K$, of cap $q-2$ by the hit. Apply the independent addition in README §2. Thus (6) forces $K$ square-free and subjects it to README (4).

If $H$ hits **both** families then even $K+z$ (the induced graph adjoining $z$) must be square-free for every $z\in L\cup B$. For $z\in L$ omit $z$ from the first row. That row paired with $N(d)$ still hits since it contains $d$. A top avoiding it and $H\cup\{c\}$ would have to contain $z$, and deleting $z$ leaves a missed member of $\mathcal C$. A $(q-1)$-set avoiding all three would itself belong to $\mathcal D$. This justifies the same addition. Exchange ends for $z\in B$. In particular if $H$ hits only $\mathcal D$, a square closing at $z\in L$ on three points of $K$ forces a member of $\mathcal C$ avoiding $H$ and anticomplete to $z$.

## 2. Paired rows and a replacement at two full degrees

Use six letters $l_i,b_i$ for $i=0,1,2$ and five digits in cyclic order $012340$. Join $l_i b_j$ for $i\ne j$. Digit $s$ sees both letters of index $k_s$, where
$$
                         (k_0,k_1,k_2,k_3,k_4)=(0,1,0,1,2).
$$
There are no other edges. The letters form a six-cycle. The two letters seen by a digit are nonadjacent and consecutive digits see disjoint pairs. Thus there is no site triangle. Each independent triple includes a letter. An independent triple of letters must be one whole shore and blocks every digit. Consequently an independent four uses two letters and two digits and there is no five. Digits of different indices leave just the matched pair at the remaining index.

**Paired hit lemma.** Give every $l_i$ row $L$ and every $b_i$ row $B$ on $E$. Give the digits independent rows $W_s\subseteq T$, disjoint for consecutive digits. It suffices that

* each of $W_0\cup W_2,W_1\cup W_3$ hits both $\mathcal C$ and $\mathcal D$,
* each of $W_0\cup W_3,W_1\cup W_4,W_2\cup W_4$ hits the anchors.

Indeed the rows are independent and disjoint on edges. A letter in a triple restores an endpoint. In a four the first bullet pays two by whichever letter occurs. The second pays two because both endpoint rows occur and the old selection lies in $T$. This proves (5) on $|E|+11$ points. For example, given disjoint independent anchor hits $R,S$, use $(P,R,S,Q,\varnothing)$, where $P,Q$ are independent in $T$, disjoint from $R,S$ respectively. Only the two simultaneous tests on $P\cup S,R\cup Q$ and the anchor test on $P\cup Q$ remain.

**Seven-vertex replacement.** Take distinct $x_0,x_1\in L$ and distinct $y_0,y_1,y_2\in B$ with all six $x_i y_j$ present. Write $R_i=N(x_i)\cap T$ and $S_j=N(y_j)\cap T$. Assume
$$
             R_0\cap R_1=\varnothing,\qquad S_2\cap(S_0\cup S_1)=\varnothing.      \tag{7}
$$
Then (5) holds with no endpoint degree restriction. Thin $l_i$ to $L-\{x_i\}$ and $b_i$ to $B-\{y_i\}$ for $i=0,1$, keeping index 2 full. Give the digits the following rows on the same $E$.

| Digit | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| Row | $\{x_0\}\cup S_0$ | $\{y_1\}\cup R_1$ | $\{y_0\}\cup R_0$ | $\{x_1\}\cup S_1$ | $S_2$ |

Every $R_i$ is disjoint from every $S_j$ by $x_i y_j$. The same edges ensure independence within the digit rows. Together with (7) and the omitted letter contacts this verifies all mixed triangle tests, even with $S_0\cap S_1\ne\varnothing$.

A member of $\mathcal D$ avoiding $R_i$ contains $x_i$, since otherwise $x_i$ can extend it together with $d$. Likewise a member of $\mathcal C$ avoiding $S_j$ contains $y_j$. Hence pairs 02 and 13 each meet both families.

* Any two independent letters together exclude at least one full endpoint row from the old selection. Two on one shore cover that row. For a matched pair the two potentially present exceptions are adjacent. Thus a triple with two letters pays one. A four with 02 or 13 pays two using the preceding hits. For 03 the remaining pair is full and $S_0$ hits the anchors.
* In a triple with one letter and 02 or 13, a compatible old $q$-set would have to use the one omitted contact. Deleting it leaves a missed member of the corresponding family. For 03 both available letters are full.
* For 14 or 24 put $i=0$ or $1$ respectively. The available letters have index $i$ and the digit rows include $S_2,R_{1-i}$. With $l_i$ a compatible old $q$-set must use $x_i$. Deleting it leaves a member of $\mathcal C$ missing $S_2$, hence containing $y_2$, impossible by $x_i y_2$. With $b_i$ the same argument forces $y_i$ and $x_{1-i}$ together. With both letters an old $(q-1)$-set must miss $L$ or $B$. In the first case it needs $y_2$, excluded by $b_i$, and in the second $x_{1-i}$, excluded by $l_i$.

These are all cases, proving the claimed order and cap.

Here is one way to vary the seventh row. Require only the four edges to $y_0,y_1$ and (7). The two edges to $y_2$ were used only for the triples with $l_i$ in the last bullet. Therefore under (6) some $i$ must admit an independent $(q-1)$-set in $E-L$ containing $y_2$, avoiding $S_2$ and the other digit row of the pair, and anticomplete to $x_i$. It is a critical anchor set for erasing $cx_i$ on the original graph. This restriction uses actual tops for each proposed $y_2$.

**Block consequence.** Suppose $P=N(x_0)\cap N(x_1)$ has size at least four and a third vertex $d$ sees all of $P$. Under (6) the graph on $P$ joining pairs whose entire common neighbourhood is $\{x_0,x_1,d\}$ is a matching. From a two-edge path choose its centre for $y_2$, leaves for $y_0,y_1$ and any fourth point for $c$. The two empty intersections (7) follow respectively from $P\subseteq N(d)$ and $\{x_0,x_1,d\}\subseteq N(c)$. This is forbidden by the replacement.

## 3. At least four shared contacts

For an independent triple $P$ write $D(P)$ for all vertices adjacent to at least two of its members. Suppose two distinct points $c,W$ see all three. We prove (5) when $|D(P)|\le3$.

### Two shared contacts

Delete $P,c,W$. On the remaining graph name the restricted neighbourhoods of the triple $x,y,z$ and of $c,W$ respectively $a,b$. The first three rows are pairwise disjoint by the shared-contact count. Each is disjoint from each of the last two by triangle freedom. There is no requirement on $a\cap b$. Install these fourteen sites, using hexadecimal labels and a dot for an empty row.

~~~text
site    0 1 2 3 4 5 6 7 8 9 A B C D
row     x x x y y y z z z a a b b .
edges   09 0A 0D 15 16 19 1B 23 27 2A 2C 38 39 3D 46 49 4B 4C 57 5A 5C 6A 6D 79 7B 8A 8B 8C BD CD
~~~

The sites are triangle-free, with no equal-row or $a,b$ edge. For every independent site set $I$ the finite inequality is
$$
          |I|\le 2+\max\{\#\text{ of }x,y,z\text{ used},\ \#\text{ of }a,b\text{ used}\}.       \tag{8}
$$
Count distinct names, even if a row happens to be empty. Restore the indicated members of the better shore. Each shore is independent, giving the claimed cap. The order is $|J|-5+14$.

### Three shared contacts

Call the third contact $U$ and label $P=\{d,X,Y\}$ so $U$ sees $d,Y$. It may also see $X$. Expose $cd$ and keep $E$, including $X,Y,U,W$. Write
$$
 A=L-\{X,Y\},\quad B'=B-\{U,W\},\quad
 (R,S,T_0,J_0)=(N(X),N(Y),N(U),N(W))\cap T
$$
with the intersection taken componentwise. In the table only, $B,T,J$ stand for $B',T_0,J_0$ and a string denotes union, using singletons for $X,Y,U,W$.

~~~text
site    0   1  2  3   4  5 6 7  8   9  A
row     AXY AX AX BUW BU B R WS UWS YT YJ
edges   04 05 06 13 15 17 1A 23 24 28 29 36 47 4A 58 59 67 6A 79 8A
~~~

Neither $X$ nor $Y$ sees $B'$ since any such point would be a further shared contact with $d$. Also $R\cap S=\varnothing$ by the same shared-contact count. The edges $XW,YU,YW$ give all the other required disjointness among the four $T$ rows, with $R\cap T_0$ unrestricted. The rows are independent, including $UWS$ because $Y$ sees $U,W$. Adjacent rows are disjoint and the sites are triangle-free.

For an independent site choice $I$, let $Z$ be the chosen old points among $X,Y,U,W$. Denote occurrences in the union of the selected table entries by brackets, e.g. $[A]$. Write $[T_0]$ for selection of site 9 and $[J_0]$ for selection of site A. Define
$$
\begin{aligned}
 p&=[A]\big(1+[T_0\text{ used or }U\in Z]+[J_0\text{ used or }W\in Z]\big),\\
 r&=[B']+[R\text{ used or }X\in Z]+[S\text{ used or }Y\in Z].
\end{aligned}
$$
After removing $Z$, one can restore $p$ points of $\{c,U,W\}$ or $r$ points of $\{d,X,Y\}$. Indeed the other old neighbours of $U,W$ outside $T$ lie in $A$ after the distinguished points are removed. Those of $X,Y$ in $B'$ are absent by hypothesis. Previously selected points are always compatible with the remaining old part.

The second finite inequality is
$$
               |I|+|Z|\le2+\max(p,r)\qquad (|I|\ge3).                    \tag{9}
$$
For $|I|\le2$ keep the old selection unchanged. This proves the cap at order $|J|-2+11$. It finishes the proof of (5) for the stated triples.

**Finite verification rule for (8) and (9).** In each edge list the neighbour lists of adjacent sites have empty intersection. Iterate through all subsets of the site labels and skip any containing a listed pair. In (8) take the two distinct-name counts. In (9) skip sizes below three and iterate through all sixteen $Z$, skipping those containing $XW,YU,YW$ as a pair or meeting the union of the selected rows in a distinguished point. Test (9) including the possibility $Z=\{X,U\}$. The histograms before the size and $Z$ tests are $1,14,61,105,75,19$ and $1,11,35,39,14,1$. Both inequalities have kernel proofs and separate Python checks in §6.

### Counting all triples in the same common neighbourhood

For distinct vertices $a,b$ put $P=N(a)\cap N(b)$, $k=|P|\ge3$ and $t_v=|P\cap N(v)|$. Under (6) each triple in $P$ must have at least two further shared contacts. Counting each contact once per covered triple gives
$$
 \sum_{v\ne a,b}\left(\binom{t_v}3+\binom{t_v}2(k-t_v)\right)\ge 2\binom{k}3.       \tag{10}
$$
There is also a pair bound, writing $\lambda_{ij}=|N(i)\cap N(j)|$,
$$
           \sum_{\{i,j\}\subseteq P}(\lambda_{ij}-2)
               \ge \binom{k}2-\lfloor k/2\rfloor.                           \tag{11}
$$
Join pairs in $P$ of weight $\lambda_{ij}-2=0$. This graph is triangle-free and the ends of each two-edge path have weight at least two. Indeed each of the two extra contacts must see that pair. If there are $e$ zero pairs, there are at least $e-\lfloor k/2\rfloor$ pairs at distance two. To see it, at each nonisolated vertex $v$ the number at distance two is at least the average degree of its neighbours minus one, by triangle freedom. The sum of those averages is at least $2e$, since each edge $uv$ contributes $d_u/d_v+d_v/d_u\ge2$ in this auxiliary graph. Count each distance-two pair twice and round up. Charging one on every positive pair and another on distance-two pairs proves (11).

## 4. A rank-11 control on a single critical graph

In the graph6 order of G52 in [check.py](check.py), starting at zero, erase $17$–$23$ and $27$–$50$. The resulting 52-vertex triangle-free graph has 281 edges and 12,099 tops of size 11. Every edge is critical and every nonedge occurs in a top. Yet **no** ordered edge $cd$ admits an independent subset of $T$ meeting $\mathcal D$. In contrast §2 applies at
$$
               (c,d,x_0,x_1,y_0,y_1,y_2)=(1,16,9,29,4,13,41).
$$
All seven degrees are 11 and $S_0\cap S_1=\{26\}$. Building the output directly and checking it gives 61 vertices, 368 edges and 18,217 tops of size 13. The same input also exercises §3 with $P=\{0,12,51\}$. Its pairwise common neighbourhoods are $\{39,43\}$ for both pairs involving 12, and $\{39,40,43\}$ for the remaining pair. It demonstrates that edge criticality and common tops alone do not force the hits, even allowing a choice of edge. This control has seven nonedges without a common neighbour, so fails the diameter test of README §3. No extremality or counterexample to (6)'s full set of restrictions is claimed.

For reproduction enumerate all tops in increasing order. For every edge check a ten-set off both neighbourhoods by increasing selection and by include/exclude branching. For each ordered edge with $d(c)<11$, start with the old parts of the tops through $d$ and candidate pool $T$. Pick a set with smallest intersection with the pool and branch on its first selected point in every possible position. Delete previous candidates of that intersection, the chosen point and its neighbours, and discard the sets hit. An empty family succeeds, an empty required intersection fails. Independently enumerate maximal independent subsets of $T$ by pivoting on the complement, testing the family by bit masks. This suffices by monotonicity. At degree 11 check the actual $N(c)-\{d\}$ obstruction. The nonexistence checks only need verified independent ten-sets, so even a subfamily ruling out every row would suffice.

## 5. What is forced at rank 11?

The following bounds are self-contained with the finite checks below. They aim to locate the degree obstruction without relying on published exhaustive upper bounds. Under (6) at $q=11$ we obtain

| $m$ in this calculation | Minimum edges | Minimum vertices of degree 11 | Degree range for both individual hits |
|---|---:|---:|---|
| 58 | 300 | 20 | 7 to 10 |
| 59 | 316 | 42 | 8 to 10 |

Thus there is always an edge with **both** degrees 11, since the degree-11 vertices cannot form an independent set. No union of rows confined to $T$ works at that edge for either endpoint family. The two cases describe the scope of this particular calculation. The stronger published upper bound [$R(3,12)\le59$](https://www.ramseygraphs.org/cell/3/12) would leave just the first line. We do not use that external bound.

The lower end follows by verifying the 66-vertex graph of [Kolodyazhny](https://www.ramseygraphs.org/graph/3-14-66-1) from its [adjacency matrix](https://www.ramseygraphs.org/graph/3-14-66-1/adjacency.txt). The graph6 encoding in endpoints.py gives 420 edges, no triangles, and 69,092 tops of size 13, using the two independent checks of README §6. Thus $m+8=M(13)\ge66$.

### Two small floor improvements

Use $f_k(n)$ and $F$ of README §6, with its proved $f_5(14)=20$. We raise $f_6(19)$ from 36 to 37 and $f_8(30)$ from 80 to 81. A vertex of degree $d$ in an $n$-vertex graph with $e$ edges at cap $k$ has neighbour degree sum at most $e-f_{k-1}(n-1-d)$. Equality means that its closed-neighbourhood deletion attains that floor.

First identify the graphs at $(k,n,e)=(4,11,15),(5,14,20)$. Both have minimum degree at least two, by $M(3)\le8$ in the first case and $f_4(12)=20,f_4(13)=26$ in the second. A two has neighbour sum at most five, so touches another two. Three consecutive twos are impossible. Delete the closed neighbourhood of the first, leaving the third at degree at most one, contrary to the minimum degree two at $(3,8)$ or $(4,11)$ respectively. Therefore the twos are paired and their other neighbours are threes.

* At $(4,11,15)$, with $t$ fours there are $3+t$ twos. Here $F(2),F(3),F(4)=-6,3,6$, so $\sum F=6-6t\ge0$. Parity gives $t=1$. The four sees four independent threes. Each needs a two by neighbour sum at most $15-f_3(7)=9$. This uses all four outside spokes of the twos. The four threes have one stub each going to the last two threes, who must be adjacent and split the four stubs evenly. The two stubs at either last vertex correspond to the same pair of twos. Otherwise take the two incident spoke vertices, the other last vertex and the two unmatched twos to obtain five independent points. This gives the unique graph $H_{11}$ with hexadecimal edges
  $01,23,04,15,26,37,48,58,68,78,49,59,6A,7A,9A$.
* At $(5,14,20)$ there is a pair of twos by the degree sum. Call them B,C and call the outside neighbour of B vertex D. Removing B,C,D leaves $H_{11}$ since the degree sum at the neighbours of B is five. The outside neighbour of C is now a two, by the minimum degree in the remainder. By symmetry name it 0. The two neighbours of D in $H_{11}$ form an independent pair which together with 0 hits all independent four-sets there, since otherwise one could append C,D. The only possible pair is $1,4$, by listing the independent pairs and four-sets. Thus $H_{14}$ adds $BC,BD,0C,1D,4D$.

At $(6,19,36)$ the minimum degree is at least two since $f_5(17)=38,f_5(18)=45$. A four has neighbour sum at most 16. Equality leaves $H_{14}$ and four independent neighbours of the deleted centre, with nonempty independent rows of sizes at most five and total 12. For each choice of $j=2,3,4$ row positions the union must hit all independent $(7-j)$-sets of $H_{14}$, by appending the $j$ neighbours. This is impossible by the following enumeration. Use nondecreasing row sizes, try all rows of each indicated size in order, allow repeats and test all newly completed subsets of positions. There are $14,71,164,175,70$ rows at the five sizes.

| Sizes | Passing prefixes of length 2 | Length 3 | Length 4 |
|---|---:|---:|---:|
| 1155 | 0 | 0 | 0 |
| 1245 | 4 | 0 | 0 |
| 1335 | 40 | 0 | 0 |
| 1344 | 40 | 8 | 0 |
| 2235 | 100 | 16 | 0 |
| 2244 | 100 | 120 | 0 |
| 2334 | 670 | 320 | 0 |
| 3333 | 3534 | 4536 | 0 |

Consequently each four leaves at least 21 edges and we may subtract two at $d=4$ from $F$. The adjusted values for $0\le d\le6$ are $-90,-59,-32,-11,2,15,20$, bounded above by $13d-50$. Summing gives at most $13\cdot72-50\cdot19<0$, impossible. This proves the first improvement.

Recompute with that floor. At $(7,23)$ one has $f_7(23)=46$ and $F(d)\le20(d-4)$, with equality only at four. So 46 edges force regular degree four. At $(8,30,80)$ one has $F(d)\le24d-128$, with equality only at five and six. Summation gives zero, so all individual deletion bounds are tight, with twenty fives and ten sixes. Every six has neighbour sum $80-46=34$, thus four six-neighbours. Every nonadjacent pair of sixes has exactly two common neighbours since deleting the closed neighbourhood of one leaves the other of degree four. In the induced graph of the ten sixes, each vertex starts twelve nonreturning walks of length two. They end at only five nonneighbours, each reached at most twice, a contradiction. This proves the second improvement.

### Final arithmetic

Both degree calculations of README §6 now give $M(10)\le51$ and $f_{10}(46),f_{10}(47),f_{10}(48)=183,197,210$. At rank 11 the respective upper lines for $F(d)$ at orders $58,59,60$ are
$$
 30-44(11-d),\qquad 13-43(11-d),\qquad -2-44(11-d).
$$
Thus order 60 is impossible. At 58 and 59 the total deficit from degree 11 is at most 39 and 17 respectively, at most 38 in the first case by parity. This proves the table with §1. In particular, even without finding any endpoint hits, the self-contained calculation proves nine at $q=11$ whenever $M(11)\le57$.

Under (6) the blocks of §3 must actually occur. Summing $k=|N(a)\cap N(b)|$ over unordered nonedges gives $\sum_v\binom{d(v)}2$, at least 2810 or 3075 respectively by balancing the degree sum. There are at most 1353 or 1395 nonedges respectively. Thus the sum of $(k-2)_+$ is at least 104 or 285. Off both closed neighbourhoods the cap is nine, by restoring both points. Hence $k\le M(9)-m+2+d(a)+d(b)\le67-m$ by README §6. There must be at least 15 or 48 distinct indexing pairs respectively with $k\ge3$. Each imposes (10) and (11), even if some common neighbourhoods coincide.

## 6. Reproduction and hand-off to 111

From the repository root, use Python 3.10+ with assertions enabled, Bash and Lean 4.33.1 as in README §8.

~~~bash
set -eu
d=RamseyRelative/Parallel/108-nine
python3 -B "$d/check.py"
python3 -B "$d/ceiling.py"
python3 -B "$d/endpoints.py"
tmp=$(mktemp -d)
cp "$d/Endpoints.lean" "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH="$PWD"
  lean -j2 -DwarningAsError=true -o Endpoints.olean Endpoints.lean
  leanchecker -v Endpoints
  leanchecker -v --fresh Endpoints
)
~~~

* [Endpoints.lean](Endpoints.lean) imports Init. The kernel proves (8) and (9) with no axioms. The final arithmetic implication selection_cap reports only propext, Classical.choice and Quot.sound. Compilation and both replays passed. The graph restorations and the counting arguments are paper proofs.
* [endpoints.py](endpoints.py) checks the Lean edge lists, enumerates both site inequalities and checks the paired graph (histogram $1,11,34,36,11$). It independently maximizes over available sites for every allowed pattern of selected distinguished points and exterior row contacts in (7). It runs §4 and the order-66 witness with the extended graph6 reader in [check.py](check.py).
* [ceiling.py](ceiling.py) tests the small extensions both by listing actual sets and by a separately specified adjacency table with include/exclude induction on every mask. It checks the floor recursion by the convex relaxation and integer degree sums. No external solver result is an input.

**Still open.** We have not forced a paying edge or triple on a rank-11 extremizer under (6). A concrete next target is to combine (10)–(11) across intersecting common neighbourhoods with the matching restriction of §2. In a block dominated by a third vertex test every choice of $c$ and the possible $y_2$ on those same labels. Where the two edges to $y_2$ fail, retain the required $cx_i$ anchors from §2. The 52-vertex control does not supply these data for an extremizer.

For comparison, at a least failing cap $C=q+2$, any of the new constructions on an actual rank-$q$ extremizer forces total two-centre loss at least ten for an intrinsic cap-$q$ remainder, by README §7. At $C=13$ loss nine requires the rank-11 restrictions above. If the full-order remainder admits a good signing, the restrictions apply to each of the two resulting triangle-free graphs separately. The signing assumption is essential to this last transfer. There is no substitution of a sum of local charges for actual loss.
