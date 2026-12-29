# 100 · Three ranks on an induced remainder

**Four roots admit exactly 21 sites.** The gain is **17** before deleting shared contacts. This is optimal under the full subset profile, allowing unequal group sizes and arbitrary triangle-free contacts. The same argument gives the exact optimum for one through five roots. A second extensible graph gives gain at least $2t+11$ for every $t\ge7$.

The host result uses the original safe roots and the actual induced remainder. It allows edges in every copied row. For example, in a minimum-marked first failure whose marked graph is connected and spanning, after a three-rank loss of fourteen, **every intrinsically safe four-set with exactly three shared exterior contacts has at least sixteen vertices in nonbipartite components of its private rows**. Section 5 strengthens this to components with a specific obstruction to an independent cover. This improves the three-contact boundary of [94 §5](../94-synthesis/Bridge.md). There is no assertion that such a four-set always exists.

## 1. The site problem

Partition a simple triangle-free graph $F$ into $W$ and $t$ nonempty independent groups $A_i$. For $K\subseteq[t]$ write $F_K=F[W\cup\bigcup_{i\in K}A_i]$. Require

$$
  \alpha(F_K)\le 3+|K| \qquad\text{for every }K. \tag{1}
$$

Equivalently, each independent set has size minus number of occupied groups at most three. This follows by taking precisely its occupied groups in (1), and conversely by inclusion. The gain is $g=|F|-t$.

| $t$ | Body size | Group sizes | Sites | Gain | Status under (1) |
|---:|---:|---|---:|---:|---|
| 1 | 8 | 4 | 12 | 11 | exact |
| 2 | 7 | 4, 4 | 15 | 13 | exact |
| 3 | 6 | 4 each | 18 | 15 | exact |
| 4 | 5 | 4 each | 21 | 17 | exact |
| 5 | 5 | 4 each | 25 | 20 | exact |
| 6 | 4 | 4 each | 28 | 22 | upper bound 23 |
| $t\ge7$ | 4 | seven 4s, then 3s | $3t+11$ | $2t+11$ | lower bound |

**Two controls.** Adding an isolated edge to the *site graph* of [93 §1][93] raises the allowable surplus from two to three. The endpoints are in $W$, so every subset including the empty one gains exactly one in independence. For four groups the result has $16+2=18$ sites and gain 14. The large-$t$ version of 93 similarly gives $2t+5$. A direct change of modulus fails. If on four indices the only edges between each earlier and later group are $a$ to $a+1\bmod 4$, indices 0 and 2 in each of four groups give eight independent sites, exceeding seven. This persists if only consecutive groups are linked, and is independent of the attachments to $W$.

## 2. Explicit constructions

Number sites from zero with $W$ first and groups consecutive. In the next tables the entry at site $v$ is a hexadecimal integer whose set bits are exactly its neighbours **below** $v$, with bit zero for site zero. Reflect these edges. No others are present. Each line after the first is one group.

**Five groups.** Take the first 21 entries for four groups.

~~~text
0 0 2 1 0
a c 10 1
18a 1a4 12 83
235 1114 442 88c
8215 b908 10453 48c1
41a 109134 54261 a4888
~~~

For instance the first four groups give 59 edges. All sixteen values of $\alpha(F_K)$ are exactly $3+|K|$, including $\alpha(W)=3$. The fifth group raises the total to 83 edges. All 32 values are again exact.

**Seven groups.** Take the first 28 entries for six groups.

~~~text
0 1 2 5
1 2 4 8
a1 92 34 48
8a1 4c2 914 348
4641 8c82 2834 1158
82821 cc482 11114 25248
88a821 948482 331114 424268
6482a21 8948482 a213114 1564248
~~~

Here $W$ is a four-cycle. We check the empty subset with the others, even though its bound is slack.

**One to three groups.** Use the following decimal masks. The first column of data gives the full symmetric rows within $W$. The second gives the four neighbourhoods in $W$ for each successive group. Between different groups join exactly the pairs whose masks are disjoint.

| $t$ | Body rows | Group rows into the body |
|---:|---|---|
| 1 | 18 33 72 132 193 194 52 56 | 22 41 74 133 |
| 2 | 2 1 24 36 68 72 48 | 5 25 38 74 / 37 50 66 73 |
| 3 | 2 1 8 4 32 16 | 1 6 26 42 / 6 17 37 40 / 21 25 26 36 |

**Extension lemma.** In either the five- or seven-group graph use the following auxiliary colors. The color 3 represents no attachment. These are labels for making new site edges, unrelated to a signing of a host.

~~~text
5   00112  3012 3012 3012 3012 3012
7   3012   1320 1203 1320 1200 3120 2201 1201
~~~

For $a=0,1,2$, class $a$ is independent. In every $F_K$, restriction to colors $\{3,a\}$ has independence at most $2+|K|$, and restriction to color 3 alone has independence at most $1+|K|$. These finite claims and (1) are checked below.

Add any number of independent triples indexed by $\mathbb Z/3$. Site $a$ of each triple sees exactly class $a$ in the original graph. Between successive or nonsuccessive triples in increasing order use the matching $a\mapsto a+1$. A triangle with one new vertex is excluded by class independence, one with two by the distinct colors at a matching edge, and one on three new groups by $1+1\ne1\bmod3$.

At most one triple contributes two or more selected sites, since two two-subsets meet across a perfect matching of triples. If no such triple occurs, (1) on the original graph suffices. A double leaves only color 3 and the missing color available there. A triple leaves only color 3. The two restricted bounds pay exactly the extra one or two. This proves (1) for every subset of old and new groups. Starting from five gives $2t+10$ for $t\ge5$, starting from seven gives $2t+11$ for $t\ge7$. At six there is thus also a gain-22 option with one triple and five fours, useful for assigning fewer copies to a costly row.

**Verification of the finite graphs.** [check.py](check.py) checks the simple graph, independent groups and empty common neighbourhood of every edge. For each allowed set $B$, it computes the exact independence number by

$$
 a(\varnothing)=0,\qquad a(B)=\max\{a(B-v),1+a(B-N[v])\}.
$$

The branches exhaust avoidance and use of $v$. A second calculation enumerates increasing independent lists, extending by each larger vertex still allowed and removing neighbours. It records maxima by the exact group mask, then takes the maximum over submasks. These procedures agree for every group subset in all seven graphs, including the four further restrictions on each extensible graph. The five-group graph and its four-group restriction also have a separate Lean proof (§6).

## 3. Upper bound for arbitrary contacts

**Finite lemma.** A graph satisfying (1) with $w=|W|=6,7,8$ cannot have $10-w$ groups of size four. For this exclusion it suffices to impose (1) through **pairs** of groups and triangle freedom, with the neighbourhood budget below derived from (1) on all groups.

Each group has at most four vertices by the singleton profile. Also $w\le8$. Six triangle-free vertices have an independent triple, by considering three neighbours or three non-neighbours of a vertex. On nine vertices with independence at most three, each vertex has degree at most three and at most five non-neighbours other than itself, forcing an impossible cubic graph of odd order.

Write $r$ for the number of groups of size four. Discard the smaller groups when proving the finite lemma. Given the lemma, $|F|\le w+3t+r$, with $r\le1,2,3$ for $w=8,7,6$ respectively. For $w\le5$ use $|F|\le5+4t$. Taking $r\le t$ as well proves the claimed optima and $g\le3t+5$ for every $t\ge4$.

### First proof of the finite lemma

[upper.py](upper.py) uses no precomputed graph catalogue. Here are all the reductions and counts.

1. Start from the empty body. When adding a vertex its neighbours must be independent and must hit all old independent triples. These tests are sufficient to preserve both conditions on $W$. Deleting the final vertex shows completeness by induction. Canonicalize by sorting vertices by degree and minimizing the adjacency tuple over all permutations inside ties. Isomorphic bodies have identical sets of candidate tuples, and equality of tuples gives an isomorphism.
2. A group of four has an unordered multiset of four independent neighbourhoods in $W$. Copies with identical rows are allowed. For every independent $I\subseteq W$, add every group site missing $I$ and require a total at most four. This is precisely its singleton profile. Sorting only chooses names inside a group.
3. Join different groups provisionally by **all** pairs having disjoint body neighbourhoods. Every possible completion is a subgraph of this graph, since a common neighbour would give a triangle. For an independent $I$ in the body, select $k\ge2$ available sites in the first group. The available second-group rows avoid $I$ and meet all $k$ chosen rows. Take them all and test total size at most five. At $k\le1$ the singleton test already suffices. Thus pair compatibility is exact in the provisional graph. List all nondecreasing mutually compatible tuples of $10-w$ types. Retain a repetition if the type is compatible with itself. Permuting the groups permutes the tests.
4. On each provisional graph enumerate independent sets in increasing order, pruning on excess over three. A violation persists on every subgraph obtained by removing cross edges. If valid and still containing a triangle, the triangle is internal to the groups collectively. Branch by deleting each of its three edges in turn. Every triangle-free completion omits at least one. Repeat until a violation or a triangle-free graph. No triangle-free leaf survives.

| $w$ | Bodies | Group types summed | Compatible tuples | Passing provisional graphs | Valid nodes with triangle incl. roots |
|---:|---:|---:|---:|---:|---:|
| 6 | 15 | 1543 | 4079 | 107 | 429 |
| 7 | 9 | 110 | 0 | 0 | 0 |
| 8 | 3 | 2 | 0 | 0 | 0 |

### Independent proof with local constraints

[pairs.py](pairs.py) starts from an edge bound instead of generating all bodies. Use $h=10-w$ four-groups. Every body vertex $y$ sees every group, or $y$ and four sites violate its singleton test. In a fixed group the body vertices seeing exactly one site must have distinct such sites. Two with the same unique site would be nonadjacent by triangle freedom and could take the other three sites. Thus each group costs at least $w-4$ extra contacts beyond one per body vertex. Since the entire neighbourhood of $y$ is independent,

$$
 \sum_{i=1}^{h} (|N(y)\cap A_i|-1)\le 3-d_W(y),
 \qquad h(w-4)\le 3w-2e(W). \tag{2}
$$

* At eight the minimum body degree is at least two by the non-neighbour argument. Equation (2) forces every degree to be two. The cycles must be one eight-cycle or two four-cycles, both impossible.
* At seven there are at most six edges. A bipartite body would have an independent four-set. An odd cycle must have length five, and is chordless. The remaining vertices must be adjacent, since otherwise with at most one further edge they can take two nonconsecutive cycle vertices. This leaves $C_5+K_2$.
* At six there are at most five edges. A nonbipartite body is $C_5$ and an isolate. In a bipartite body the two parts have size three. A deficient subset of one part together with all its non-neighbours in the other would be an independent four-set. Hall's condition gives a perfect matching. With one extra edge there is one type. With two extra edges they either join the same two matching pairs (a four-cycle by triangle freedom), or use all three pairs, meeting the middle pair at different endpoints or the same endpoint. This lists all possibilities up to permuting matched pairs and their endpoints.

The program grows each group by choosing the nonempty four-bit contact mask of each successive body vertex. Adjacent vertices must have disjoint masks. Every independent $I$ in the body must hit at least $|I|$ sites of this group by the singleton profile. Order the four incidence columns decreasingly in lexicographic order. At the first differing row the earlier column must contain the 1. Any four columns can be so ordered. Reserve $w-4$ units per unassigned group from (2), and enforce the budgets at each body vertex. Use nondecreasing group tuples, including possible repetitions.

For two groups, any independent six-set violating their bound must use at least two sites in each by the singleton test. For each independent $I$ in the body complete it to six in these two groups in all such ways, avoiding $I$ in the chosen rows. At least one allowable cross edge between the choices must be present. Discard a pair with no option for any one of its tests. For a tuple of remaining groups, use one variable per allowable edge. Each six-set gives the preceding positive disjunction. Each possible triangle across groups gives a negative disjunction. Whenever a clause has only one possible literal, force it. An empty clause is a contradiction. Every forced value follows from a necessary condition, with no solver or guesses.

In order of the matching, one extra edge, four-cycle, different endpoints, same endpoint, odd cycle and isolate, and finally the seven-point body, the numbers of tuples reaching propagation are **56, 49, 0, 2, 0, 0, 0**. All 107 contradict by propagation alone. The two programs share no enumerator, input table or rejection routine.

### Growth with many roots

The optimal gain under (1) is $2t+O(1)$. Here is an elementary, very loose upper constant. Give each four-group an arbitrary ordering and color each pair by its $4\times4$ adjacency matrix, read earlier group to later. With $d=2^{16}$ colors, let $B_1=1$ and $B_{k+1}=1+dB_k$. From $B_{3d+1}$ groups, repeatedly take the earliest and retain a largest color class among its later partners. Among the first $3d$ choices three have the same forward color. Those and the final choice give four groups with a common matrix.

Its diagonal is zero by triangle freedom on three groups. Each two-index principal block contains a 1, else those two indices in all four groups give eight independent sites. Orient each pair of indices along any 1 in its block. In a tournament on four vertices some vertex has two outgoing neighbours, giving a transitive triple. Placing its source, middle and sink in three successive groups makes a triangle. Hence $r<B_{3d+1}$, and the claim follows from $w\le8$ and §2. The optimal additive constant for large $t$ remains open.

## 4. Reusable replacement lemma on the actual graph

Let $G$ be finite, simple and $K_4$-free. Write $\mathcal M(H)$ for the set of edges lying in triangles of $H$, and $m(H)$ for its size. All other edges are bare. A safe set contains neither a bare edge nor a triangle. Its intrinsic maximum in $H$ is $S(H)$. An intrinsically safe selection on an induced restriction is safe in the larger graph, since an old bare edge cannot acquire a witness by restriction. An ambient rank upper bound therefore implies the intrinsic one.

**Lemma.** Let $R$ be an induced remainder of $G$ with $S(R)\le q$. Take $P=\{x_1,\ldots,x_t\}$ intrinsically safe in $R$. Choose $X\subseteq V(R)\setminus P$ containing every vertex adjacent to two or more roots. Put $T=R-(P\cup X)$ and $U_i=N_R(x_i)\cap V(T)$. For any graph satisfying (1), retain $T$, add the sites and give each member of $A_i$ precisely $U_i$ as its old neighbours. Sites in $W$ have none. The resulting graph $H$ is $K_4$-free and satisfies

$$
 |H|=|R|-|X|+g,\qquad S(H)\le q+3. \tag{3}
$$

**Proof.** The rows are pairwise disjoint. They can contain edges, but no triangle since each is seen by its root. There are no triangles on three sites. Adjacent sites have disjoint rows, so there are no triangles on two sites either. A triangle on one site consists precisely of a copy and an edge inside its row. A $K_4$ would therefore have to lie in $T$ or use one site and a row triangle. Both are impossible. All site edges are bare.

For any safe selection in $H$, let $I$ be its old part, $J$ its sites and $K$ the occupied groups. Every old edge marked by a new triangle already had the root as witness in $R$, so $I$ is safe in $R$. Restore **one actual $x_i$ for every $i\in K$ simultaneously**.

* A bare spoke in $R$ has no possible row witness at the copy. A second site cannot witness it either. Its old end cannot have been selected.
* A triangle using one restored root and two points of $I$ would already have occurred at a selected copy.
* A triangle using two restored roots and a point of $I$ contradicts the choice of $X$. All conflicts inside the restored set are excluded by safety of $P$ in $R$.

Thus $|I|+|K|\le q$. Since $J$ is independent, $|J|\le3+|K|$. Also $|H|=|R|-t-|X|+|F|$. These counts prove (3), including selections with no occupied group. We never required $P$ to stay intrinsically safe in $R-X$.

**Independent rows as an option.** For the same $P,X,T$, one can instead copy independent $V_i\subseteq U_i$ containing every bare contact in $T$ of $x_i$ in $R$ and covering every edge of $T[U_i]$ marked in $T$. All spokes then are bare and old markings are exactly those of $T$. A selected group misses its entire $V_i$. An opposite edge on two selected old points would have to be marked in $T$, hence covered, which is impossible. The other restoration checks are unchanged. In particular, bipartite $T[U_i]$ suffice by taking one side and adding all bare contacts, which are isolated. This case costs no new marks.

### Exact charge after an arbitrary trim

Trim $Y\subseteq V(T)$ and any sites. Let $B=T-Y$, $b_i$ the number of surviving copies from group $i$, $b_0$ the number of surviving sites of $W$, and $D_i=U_i\cap V(B)$. Write $\sigma_i(B)$ for the number of nonisolates in $B[D_i]$. For full copied rows, the marked count of the trimmed graph is exactly

$$
 \boxed{\Phi(B,b)=
 \left|\mathcal M(B)\cup\bigcup_{i:\ b_i>0} E(B[D_i])\right|
       +\sum_i b_i\,\sigma_i(B).} \tag{4}
$$

Indeed, the first term includes precisely the surviving old witnesses and those supplied by at least one copy. A spoke is marked exactly when its old end has a neighbour inside that copy's row. No other edges are marked. The union avoids counting an old edge twice. Losing a last copy can make a previously marked old edge bare. Trimming old vertices requires recomputing both terms. For the independent option (4) with $D_i=V_i\cap V(B)$ reduces to $m(B)$.

## 5. Consequences at a first failure

Assume the least failing cap $C$ for the unrestricted $K_4$-free comparison and order $n=M(C)+1$, as in [94 §§1,4–5](../94-synthesis/Bridge.md), with $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta_k(C)=M(C)-M(C-k)$. Here $C\ge12$. Use a remainder of order $n-L$ with $S(R)\le C-j$, $3\le j\le C$. For example [78 §1][78] supplies this hypothesis when every intrinsic safe selection of the remainder extends by the deleted safe $j$-set. The lemma needs only the intrinsic cap bound.

**More than three ranks lost.** If $j>3$, (3) and smaller-cap comparison give

$$
 L+|X|\ \ge\ 1+\Delta_{j-3}(C)+g. \tag{5}
$$

No optimization of the host is required. This uses only the order of the modified graph at smaller cap. For $j=4,t=4$ the established floor $\Delta(C)\ge4$ gives $L+|X|\ge22$, versus 21 from the two-rank construction with the floor $\Delta_2(C)\ge8$. The difference uses these floors, and the exact adjacent gaps may favor a different choice.

**Three ranks lost.** If $j=3$, now minimize $m(G)$ among failures of this order at cap $C$. No secondary choice of bare edges is used. Put $s=g-L-|X|$. When $s\ge0$, for every $Y,b$ as above satisfying

$$
 |Y|+|W|-b_0+\sum_{i=1}^t (|A_i|-b_i)=s,\qquad
 0\le b_0\le |W|,\quad 0\le b_i\le |A_i|,
$$

we must have $\Phi(T-Y,b)\ge m(G)$. Indeed the graph after trimming has order $n$, is $K_4$-free and has intrinsic cap at most $C$ by (3) and restriction. Thus **one feasible strict inequality $\Phi<m(G)$ excludes the case**. Equality alone gives no descent. This is the only optimization needed for the comparison test. In the independent option losing any original mark off $B$ suffices.

For the 21-site graph with four roots and $0\le s\le3$ the exact minimum over all trims is

$$
 \min_{Y\subseteq V(T),\,|Y|\le s}
 \left[\Phi(T-Y,(4,4,4,4))-(s-|Y|)\max_i\sigma_i(T-Y)\right], \tag{6}
$$

where the irrelevant $b_0$ is suppressed. Indeed no group can disappear. For fixed $Y$ all remaining deletions fit in one largest row, leaving the old term unchanged. The formula covers the full range $L=14$, $0\le |X|\le3$.

### Reduce the cost one component at a time

This refinement is optional and takes place **after** trimming. For each component $Q$ of $B[D_i]$ ask for an independent set in $Q$ meeting every edge of $Q$ in $\mathcal M(B)$. This is a two-literal clause test. For each edge forbid choosing both ends, and for each required edge also forbid choosing neither. Call a component *obstructed* if there is no such set. Every obstructed component contains an odd cycle, necessarily of length at least five. Let $p_i$ count the vertices in obstructed components of row $i$.

Keep each obstructed component in full. For every other component keep only a chosen independent cover as above, including the vertex of every isolated component. At every surviving copy use the resulting row $D'_i$. This is a further rewiring allowed in the host comparison. Equations (3)–(4) apply before this optional change.

Here is the cap check for the further rewiring. Old edges newly marked still have a root witness in $R$. Bare contacts in $R$ survive as isolated row vertices. For a selected copy and an old edge of its original row with both endpoints selected, consider the component of that edge.

* If obstructed, the copy would form a triangle with the selected edge.
* Otherwise the selected edge must have been marked in $B$. Indeed no site can witness it, by independence on that component and disjointness of original rows. The cover hits the edge and the corresponding spoke is bare because its end is isolated in $B[D'_i]$. Again this is impossible.

The other parts of the proof of (3) still apply, using the selected sites of an induced site subgraph. Replacing $D_i$ in (4) by $D'_i$ gives the exact new cost, with $\sum_i b_i p_i$ marked spokes. This test uses the markings of $B$, not those of $R$. It includes the independent option above.

### A consequence with no marked count supplied

Suppose additionally that the marked graph of $G$ is connected and spanning. Let $B$ denote the surviving old graph in any such exact-order trim. Set $f=n-|B|$, the number of original labels removed, and $\sigma=\sum_i\sigma_i(B)$ for the full rows.

**Every vertex incident with a mark has marked degree at least five in a minimum-marked failure.** Consider the graph on its marked neighbours, the link. If bipartite, erase all spokes to one side of a bipartition. Every original triangle at the centre contained a retained spoke to the other side. These retained spokes are now bare since that side is independent and original bare neighbours cannot witness any spoke. All other triangles survive, and no old bare edge was erased. Any safe selection in the modified graph was therefore safe before. At least one mark has been lost, a contradiction. A nonbipartite link contains an odd cycle and is triangle-free by $K_4$ exclusion, proving the degree bound. At degree five the link is a chordless five-cycle.

Write $c$ for the number of original marked edges crossing from the removed original labels to $B$. Every one of the $\sigma$ row nonisolates accounts for a distinct such marked spoke at its old root, so $c\ge\sigma$. The original marks meeting the removed labels number at least $(5f+c)/2$, by summing their marked degrees and adding the cut once more. All marks in the old term even after the component choices were original marks internal to $B$. By minimum marks applied again,

$$
 2\sum_i b_i p_i\ \ge\ 5f+c\ \ge\ 5f+\sigma. \tag{7}
$$

The extreme ends cannot be equal if $f>t$ and $B$ is nonempty. Equality forces marked degree five on all removed labels, with every crossing mark one of the counted root spokes. At a crossing root, a cycle of length five connects its marked neighbours in the link. If it has marked neighbours on both sides, two consecutive ones lie on opposite sides. Their edge is itself a crossing mark, so its removed endpoint must be another root. The surviving endpoint then sees two roots, impossible. Hence every crossing root has all five marked neighbours in $B$. The remaining removed labels have no marked edge to $B$ or to these roots. There is at least one such label because $f>t$. This contradicts connectedness.

In particular, at $j=3,L=14,t=4,|X|=3$, use all 21 sites with no trim. We have $f=21$ and $8\sum_i p_i>105+\sigma\ge105+\sum_i p_i$, so **$\sum_i p_i\ge16$**. Here $B$ is nonempty since $C\ge12$ and already disjoint edges give $M(C)\ge24$. This also holds for any enlarged three-point $X$ containing the mandatory contacts. For the minimal $X$, [94 (4)](../94-synthesis/Bridge.md) already forces $|X|\ge3$ using $h=2$. At equality at least sixteen row vertices must belong to obstructed components. Counting only edges or vertices on the shared labels would miss this condition. These are restrictions on the actual remainder even if it is unsignable.

**Scope of the gain.** The [thirteen-point result][68] gives $\Delta_3(C)\ge13$ when $C-3\ge3$ and may change the triangle-free realization. It does not prescribe the old labels. On a triangle-free input of cap $q$ and order $N$, the present four-root construction gives a triangle-free output and $M(q+3)\ge N+17-|X|$ because all copied rows are independent. For $|X|\le3$ this beats $N+13$. It improves the gap itself only given a sufficiently large input, for example an extremizer with these roots. On a general remainder we use (3)–(7), with no signing or identification of the remainder with a Ramsey extremizer. At three ranks the earlier $h=2$ test pays $12+\Delta(C)$ for four roots without a mark test. Our equal-cap test pays 17 under strict descent, useful at the floor $\Delta(C)=4$. Neither argument forces a universal three-rank gain of 17.

## 6. Verification and hand-off to 111

**Paper proofs** include the extension to infinitely many groups, reductions in the upper bound, host replacement, exact cost and comparison. The unrestricted bridge remains open. **Finite proofs** are the explicit graph profiles and the two independent exclusions in §3. They need no search engine, imported graph data or solver assumptions.

**Lean.** [Round100.lean](Round100.lean) imports only Init. In `Erdos151.RamseyRelative.Round100`, `sound` proves the independent-set recursion with one token per group, spending it on the first selected member. Kernel reduction proves `shape`, `four`, `profile`, `colors` and `restricted` for the 25-site table or its indicated restriction. The five axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The Lean statements do not include the upper bound or the host argument.

**Controls.** The script compares the five-group masks with the full Lean rows. It recomputes markings in all 4,614 eligible labelled six-vertex inputs with a fixed four-set, four of them with positive marked-spoke cost. For each safe old part it restores all individually available groups, then optimizes over allowed sites. This suffices since all conflicts involving two sites are bare pairs. A 15-label input has a marked pair inside the roots, three shared contacts, a lost old witness and four private edges. All 27,841 trims through four vertices check (4), including last-copy deletion. Through three, exhaustive minima also agree with (6). On a separate pentagon, five outside witnesses require the whole row. Losing one witness permits an independent cover. These are checks of the rules on small graphs, with no first-failure hypothesis.

**Replay.** Use Python 3.12 with assertions and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). From this directory run

~~~bash
python3 -B check.py
python3 -B upper.py
python3 -B pairs.py
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  cp Round100.lean "$tmp/"
  cd "$tmp"
  export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
  lean -DwarningAsError=true -o Round100.olean Round100.lean
  leanchecker -v Round100
  leanchecker -v --fresh Round100
)
~~~

**First unresolved implication.** Neither a three-rank loss of fourteen nor suitably few shared contacts and obstructed components are forced by these arguments. For 111, keep the same remainder, vary the safe roots, and try a fifth root before abandoning the four-root case. At $L=14$ a fifth root can raise the shared count from three to six while still restoring the order. With six shared contacts (7) now requires $7\sum_i p_i>125$, hence at least 18 vertices in obstructed components. With fewer shared contacts try spending surplus on a witness of a required edge, recompute the component covers, then use (4). Test strict descent against the original host.

**Provenance.** The refreshed source `research/rr-94-synthesis` was `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The target `research/rr-100-sites` was absent. Git transport failed certificate verification. The GitHub connector confirmed the source and the pinned files, which matched the local Git objects used for the isolated sparse checkout. No later source movement was observed during preparation. Reading used [94 README](../94-synthesis/README.md), [checks](../94-synthesis/Checks.md), [Bridge §§4–5](../94-synthesis/Bridge.md), [68][68] and [Thirteen.lean][lean68], [78 Returns][78], [93 §§1,6][93] and its [controls][check93]. No other Round 8 branch enters the work.

[68]: https://github.com/Drefetr/open-math-agents/blob/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen/README.md
[lean68]: https://github.com/Drefetr/open-math-agents/blob/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen/Thirteen.lean
[78]: https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Returns.md
[93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md
[check93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/check.py
