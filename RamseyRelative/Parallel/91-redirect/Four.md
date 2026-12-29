# Four exterior tops at seven rows

**The minimum rises to five.** Write $m=M(p)$ for the maximum order of a triangle-free graph of independence number at most $p$. Suppose

$$
 p\ge10,\qquad M(2p+1)<2m+p+6. \tag{E}
$$

Let $J$ be a triangle-free graph of order $m$ and independence number at most $p$. On **every critical edge** $cd$ of $J$ with $d_J(c)\ge8$, there are **at least five distinct independent $(p-1)$-sets** outside the two endpoint neighbourhoods. Consequently every edge-minimal extremizer has maximum degree at least eight and every vertex $c$ of degree at least eight belongs to at least $5d_J(c)$ independent $p$-sets. For different neighbours $d$ these sets through $c$ are distinct, since otherwise two such neighbours could replace $c$ together.

Equivalently, a critical exposure at that degree with at most four choices on even one extremizer gives $M(2p+1)\ge2M(p)+p+6$. The host application is exactly [README §7](README.md#7-examples-and-hand-off-to-94). The proof below uses only triangle-free graphs and consequences of (E), with no assumption of a least failing host. The seven-row part is a finite proof with two independent enumerations. The two-common-point case uses extremal order. Section 5 explains why a purely local transversal dichotomy would be false.

## 1. Available returns

Use [README §§1–5](README.md#1-inputs-and-output). Write $L=N(c)-\{d\}$, $D=N(d)-\{c\}$, and $T=V(J)\setminus(N(c)\cup N(d))$. A top is an independent $(p-1)$-set in $T$. Criticality gives a top and adjoining $c$ gives the upper bound. We take $s=|L|\ge7$. The case of at most three tops is already proved there. Assume there are exactly four, denoted $I_1,\ldots,I_4$.

A transversal meets every top. All transversals used below are independent inside $T$. Any of the following certificates suffices.

* Four disjoint transversals work by the split rule.
* More generally four transversals work if their only intersections are within two designated pairs and some top misses both intersections. Use that top for the anchors and put the pairs in slots 14 and 23. This is the original split rule with transversals certifying the extra units. A missed transversal after refill leaves at most $p-2$ old vertices in its column when both endpoint letters occur.
* In [condition (5)](README.md#4-a-swap-of-spare-anchors) it suffices to have three transversals $X,Y,Z$ and a top $I$ with

$$
 X\subseteq I,\quad X\cap(Y\cup Z)=\varnothing,\quad I\cap Y\cap Z=\varnothing,\quad
 2|X|+|I\cap Y|+|I\cap Z|\le |I|. \tag{5}
$$

The last inequality leaves the spare anchors needed to swap $X$ away from itself. In the finite proof we use just $|I|\ge9$. These tests all fix one matching before examining the independent set in the output.

Choose any seven vertices $z$ in $L$. For each top $I_i$ choose an injection $z\mapsto r_{zi}\in I_i\cap N(z)$. Hall's condition holds because for any subset $H$ of the seven we can add $H$ and $d$ to $I_i\setminus N(H)$ in $J$. Write $B_z=\{r_{zi}:1\le i\le4\}$, ignoring repetitions. Each is independent by triangle-freeness. In each $B_z$ choose an inclusion-minimal transversal $W_z$. Each member of a minimal transversal has a private top meeting it only in that member. Thus a minimal transversal has size at most four and meets each top in at most three points, since a four-point transversal has four distinct private tops.

A point is **common** if it lies in all four tops. Three common points immediately give (5) by taking singletons.

## 2. One common point

Let $x$ be the only common point. At least three of the seven $B_z$ avoid $x$, by the four injections. If these sets contain two different minimal transversals $Y,Z$, their intersection misses some top $I$ by minimality. Use $X=\{x\}$ and $2+3+3\le9$ in (5).

Otherwise there is one and the same unique minimal transversal $Y$ in each of these sets. It has at least two points. For every such $z$ and every $y\in Y$, deleting $y$ from $B_z$ must miss a top. That top meets $B_z$ only in $y$, and its chosen representative is $y$. For fixed $y$ the tops so obtained differ between rows by injectivity. For different $y$ they differ because they are private in the same $Y$. This needs at least six tops, impossible.

## 3. Two common points

Write the common points as $x,y$. Any transversal avoiding them gives (5) after shrinking it, together with the singleton transversals at $x,y$. Suppose no independent transversal avoids both. Put

$$
 K_i=I_i\setminus\{x,y\},\quad h=p-3,\quad U=\bigcup_i K_i,\quad
 W=T\setminus(U\cup\{x,y\}),\qquad q=4h-|U|.
$$

All of $U$ misses $x,y$, so $\alpha(J[U])=h$ and the four $K_i$ are **all** its maxima. Any $v\in U\setminus K_i$ has at least two neighbours in $K_i$. Maximality gives one and a single neighbour would be a nonadjacent single swap with $d$ at $I_i+c$, forbidden under (E) by [README §6](README.md#6-why-high-degree-occurs). This is where the swap restriction enters.

**Order budget.** For every $z\in L\cup D\cup W$ its row $N(z)\cap T$ meets all tops. For the first two sets this follows by returning the opposite endpoint together with $z$. For $W$ it follows from maximality of each top. The row is independent, so it meets $\{x,y\}$ and its part outside $\{x,y\}$ misses some $K_i$. Assign $z$ to one such $i$. A point of $W$ must see both $x,y$, since otherwise it has just one contact on the corresponding $I_i$, again impossible by the swap restriction. Thus $W$ is independent and anticomplete to $L\cup D$ by triangle-freeness.

At most two points of $L\cup W$ are assigned to any $i$, by adding them and $d$ to $K_i$. The same holds for $D\cup W$ with $c$. As $m\ge4p+5$ by the rank-ten example and the four-point step cited in README §6,

$$
 4p+5\le m=4+|U|+|L|+|D|+|W|\le 4p+8-q-|W|.
$$

In particular $q\le3$.

**A lower bound on repeated memberships.** Each point belonging to $b\ge2$ of the $K_i$ accounts for $b-1$ in $q$. Total incidences with such shared points are at most $2q\le6$. Choose a top $A$ among the four $K_i$ with at most one shared point, and denote the others by $B,C,D'$.

Each point $a$ private to $A$ has $d_U(a)\le h-1$. Indeed, its neighbourhood in $U$ is independent. At size $h$ it would equal one of the other tops, say $B$. Then $B$ intersects each of $C,D'$ in at least two points by the contact bound for $a$. This costs at least four repetitions even counting triple memberships correctly. Every point has $d_U\le h$.

Match $A$ bijectively to each other top $B,C,D'$ separately, fixing the intersection and matching along edges elsewhere. For $B$ this is Hall's theorem on the differences. A subset of $A\setminus B$ with fewer neighbours in $B\setminus A$ would replace them to enlarge $B$.

For each private $a$ the three images are neighbours of $a$ and so form an independent set, possibly with repeats. They must dominate $A$. Otherwise adding a missed point of $A$ gives an independent transversal avoiding $x,y$. Counting degree into $A$ with multiplicities gives at least $h+2$ because $a$ itself is covered three times. Write $F$ for the sum of these degrees over the private $a$.

* If all of $A$ is private, the sum counts each point outside $A$ once plus $q$ extra occurrences. Hence

$$
 h(h+2)\le F\le h(h-1)+qh.
$$

This forces $q=3$ and equality throughout. Every repeated point outside $A$ then sees all of $A$ and nothing else in $U$, since $d_U\le h$. It belongs to all of $B,C,D'$, as otherwise it could be added to the missed one. Thus each repeated point contributes two to $q$, contradicting oddness.

* Otherwise the one shared point belongs to $t=1$ or $2$ other tops. There are $q-t$ extra occurrences outside $A$. The shared point's $3-t$ images under matchings to tops missing it are outside $A$, each of degree at least two into $A$. Omit those occurrences since only private points contribute to $F$. Therefore

$$
 (h-1)(h+2)\le F\le h(h-1)+1+(q-t)h-2(3-t).
$$

Even with $q=3$, the upper bound is $h^2+h-3$ for $t=1$ and $h^2-1$ for $t=2$, both too small. This proves the contradiction.

## 4. No common point

This part needs only the four injections and the independence of the seven rows and four tops. In particular the tops are allowed to be disjoint. Fix the injections and choose the minimal prunings $W_z$ of §1 to minimize

$$
 \Phi=\sum_u \binom{m_u}{2},\qquad m_u=|\{z:u\in W_z\}|.
$$

A point used in at least two pruned rows is recorded by its **support** $e_u$ (the rows using it) and **label** $a_u$ (the tops containing it). Equal supports of different points are retained separately. The injections imply

$$
 2\le |e_u|\le |a_u|\le3.
$$

An unrecorded point of a pruned row belongs to no other pruned row. The following finite reduction suffices.

1. At a row each incident label must have a private top among those labels. Thus at most three supports can meet a row. Indeed four private tops would force singleton labels. A row on a size-three support has at most two supports, since the other points need distinct private tops outside a label of size three.
2. Each pair of rows sharing a recorded point counts one collision for that point. Across a quartet $F$ a support contributes $\binom{|e_u\cap F|}{2}$ collisions. Zero or one collision suffices for the split rule of §1. In the latter case choose any top omitting the shared point. If exactly two collisions occur on disjoint pairs, the two labels must cover all four tops, or the same split works.
3. In addition to the seven pruned rows, use as candidates any two or three recorded points whose labels have union all four tops, have nonempty intersection and each have a private top. These form minimal independent transversals since they lie together in a top. Try each such candidate as $X$ inside each possible $I$. Try for $Y,Z$ both pruned rows and these additional candidates, in any combination. Check disjointness from $X$ and disjointness between $Y,Z$ in $I$ using recorded points. This is exact for distinct pruned row indices since unrecorded points have only one use and the additional candidates use none.
4. For a pruned row with incident labels $a_1,\ldots,a_b$, bound its trace size in $I$ by

$$
 \min\left(3,\ \#\{j:I\in a_j\}+4-\left|\bigcup_j a_j\right|\right).
$$

Every unrecorded point needs a different private top outside that union. For an additional candidate use the exact trace size. Accept (5) when twice the size of $X$ and the two trace bounds sum to at most nine. This test is sufficient. An overestimate can only leave more cases for the next step.

**Finite conclusion.** For every labelled system surviving steps 1–4, all recorded points have $m_u=|a_u|$. There is a point $u$ with three uses such that each of its three rows contains a partner of label size three, and two of those partner labels are equal. Here the two partners may even be the same point. Section 6 gives two complete ways of checking the finite statement.

**Why these residues are impossible.** Let $v$ be a partner in one of those rows. The pruned row is exactly $\{u,v\}$ by minimality. Let $i$ be the unique top index missed by $v$. We claim $r_{zi}=u$. Otherwise $r_{zi}$ is outside the pruned pair. It cannot already occur in two or more pruned rows, since saturation $m_w=|a_w|$ at the proposed replacement $w$ would have used all possible representative occurrences elsewhere, one per top containing it. Replacing $u$ by this representative preserves independence inside $B_z$ and still hits every top together with $v$. The new pair is minimal because no point is common. This saves two collisions at $u$ and costs at most one elsewhere, contradicting minimality of $\Phi$.

The repeated partner label now forces the **same top** to choose $u$ in two different rows, violating its injection. This completes the no-common-point case and the theorem.

## 5. Why the order condition matters

Here is a triangle-free cap-ten example with $s=7$, exactly four tops and neither of the requested transversal packings. Take $T$ to be two isolates $x,y$ together with disjoint complete bipartite graphs on shores $A_0,A_1$ of size three and $B_0,B_1$ of size four. Add the edge $cd$ and seven independent neighbours of $c$ in $L$, with $D$ empty. For each $(i,j)\in\{0,1\}^2$ take two such neighbours except for one at $(1,1)$. Their rows in $T$ are

$$
 \{x,y\}\cup A_{1-i}\cup B_{1-j}.
$$

These rows are independent. With no selected $L$ point the cap is ten. Selecting one type permits at most two such points, seven exterior vertices and $d$. Types varying in just one coordinate permit at most four points, four exterior vertices and $d$. Varying both coordinates leaves only the seven points and $d$. The four tops are precisely $\{x,y\}\cup A_i\cup B_j$, and $cd$ is critical. Any independent set in $T$ avoiding $x,y$ lies in one $A_i\cup B_j$ and misses the opposite top. Thus every transversal uses $x$ or $y$. Neither four disjoint ones nor (5) can occur, since both common points are in every possible $I$.

The example even passes the two local swap and anchor-pair tests of README §6, checked directly in the replay. It has only 25 vertices, well short of $M(10)\ge45$. The hypothesis on order in §3 is substantive. Also, in §4 we allow the more general split with off-anchor intersections. The conclusion needed for the Ramsey comparison is the gain, without claiming a universal dichotomy between the two narrower packings.

## 6. Reproduction and proof scope

**First enumeration.** [four.py](four.py) gives each row collision degree $\sum_{e\ni z}(|e|-1)$. The maximum is four, with equality possible only for two size-three supports. At least seven collisions in total are necessary by counting the 35 quartets with at least two each, since each collision appears ten times. Enumerate nonincreasing degree sequences with even sum at least 14. At the first remaining row, exhaust all multisets of pairs and triples using later rows that fill its remaining degree. Subtract contributions and recurse. Repeated supports are legal. Apply step 2 and identify systems under permutations preserving the degree sequence. Assign every label of allowed size, fixing the first label up to permutation of the tops. Check private tops and the union constraints, then steps 3–4 and the stated residue.

**Independent enumeration.** [audit91.py](audit91.py) instead builds size-three supports one at a time and then size-two supports, up to row permutations after each addition. It keeps the incidence limits of step 1 throughout. Canonicalization refines row classes by incident edge colours and tries all permutations inside tied classes. It uses bit masks for the quartet, membership and trace checks. It retains representatives under sorting labels on equal supports and ordering membership columns by first difference. A lexicographically least label tuple under these symmetries passes both tests. A further run without these label symmetry reductions is available using the command below.

| Stage | Degree enumeration | Independent enumeration |
|---|---:|---:|
| Support systems after quartet and row symmetries | 91 | 91 |
| Systems admitting labels | 70 | 70 |
| Label assignments with each script's symmetry convention | 56,079 | 6,031 |
| Passing (5) among those assignments | 56,055 | 6,027 |
| Requiring the exchange | 24 | 4 |
| Unresolved | 0 | 0 |

The independent run without top or identical-support label reductions visits **226,380** assignments. Of those, **96** require the exchange and none remains. All exchange cases have four size-three supports, one size-two support, equality of support and label sizes, and three distinct size-three labels. The two counts of label assignments are deliberately under different symmetries. Neither script uses an external solver. The first also enumerates the example's tops and all 11 maximum independent sets, checks both local conditions, and calls the two rank methods from [check.py](check.py).

**Lean.** [Four.lean](Four.lean) checks the order budget, the two incidence estimates after the graph bounds have been supplied, and the strict decrease for exchanging one use. The four printed axiom lists contain only standard axioms. The graph reductions and representative argument are paper proofs. The finite classification is verified by the two Python programs, outside Lean.

From the repository root using Python 3.12 and Lean 4.33.1 run

~~~sh
cd RamseyRelative/Parallel/91-redirect
python3 -B four.py
python3 -B audit91.py
python3 -B audit91.py --full
lean -j1 Four.lean
~~~

**Hand-off to 94.** Replace four by five at every critical exposure with one endpoint of degree at least eight. The overall balanced inequality remains open. For the next size $k=5$, tracking supports and top labels still gives a finite reduction at seven rows. The collision degree can now reach six, and the two-common-point order argument above uses the four-top bound essentially. This supplement continues [the initial 91 commit](https://github.com/Drefetr/open-math-agents/commit/e62aeba29675886dd8975ced92145e3a7caf1a89) on the same branch, with the source still at the original 77 reference.
