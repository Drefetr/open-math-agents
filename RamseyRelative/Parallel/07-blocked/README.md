# 07 · Whole-side blockage at the alternating root

**Adding edges cannot turn the known obstruction into a blocked side.**
For all sufficiently large members of
[Obstruction](../../Components/Obstruction.md) or its
[live version](../../Components/Live.md), on either side arbitrary additions of
exterior edges leave a fixed one-vertex extension, provided the
resulting side is triangle-free of cap $C$ and the six boundary
vertices have independence at most three. All boundary contacts may
change. Section 3 finds three independent representatives per class
jointly, even when the added edges use essentially the entire degree
budget. The original greedy argument used sparse cross edges.

**General result.** Under four-way saturation, a positive
independent-set deficiency in the
induced graph left by removing any saturated support pays the
debt-one comparison (§4).
Section 2 gives an exact reduction of whole-side blockage and §5 treats
the actual deleted vertex, including a comparison allowing simultaneous
old-edge deletions. Compatibility of saturation and both blockages
without further hypotheses remains open.

Refreshed base and reference both equal
[abf2f98c4966e44b27619648dad3607abbbc4330](https://github.com/Drefetr/open-math-agents/commit/abf2f98c4966e44b27619648dad3607abbbc4330).
The comparison was identical. Branch **research/rr-07-blocked**.
The results are paper proofs with no computational enumeration or
solver premise.

## 1. The actual six vertices

Use a K₄-free ambient host of safe cap $C\ge4$, terminal labels $F$
of order $N$ and a **specified** good signing as in
[Split](../../Alternating/Split.md). A safe set avoids ambient bare
edges and triangles. Each side $H$ keeps every bare edge and the
marked edges of its sign. It is triangle-free and every independent
set in it is safe, since a triangle there would be monochromatic in
the opposite sign. We work before any edge minimization.

Call the root $r$. Label its signed link neighbours $a_0,a_1$ and
the other shore $c_0,c_1$, with $a_i c_i$ retained. The boundary
edges of this side are exactly
$$
 rp,\quad ra_0,\quad ra_1,\quad a_0c_0,\quad a_1c_1 .
$$
Indeed the alternating link propagates the spoke colours and $rp$ is
bare. Write $P$ for the other $N-6$ labels, $J=H[P]$, and $A_i,D_i,E$
for the rows in $P$ of $a_i,c_i,p$. The root has no exterior contacts.
Put $b=C-1$ and $m=b-2$. Tops, near sets and lower traces mean
independent sets of $J$ of sizes $b,b-1,m$ respectively. A transversal
hits every member of its specified family.

Adjoining $r$ gives $\alpha(J)\le b$. The four link rows are independent
top transversals, each shore jointly hits the near sets, and
$A_i\cap D_i=\varnothing$. For the hit tests insert the root and one
link vertex into a missed top, or the root and both shore mates into
a missed near set. The insertions are safe even for the opposite
spoke colour. There is no link edge within the shore and a triangle
at one inserted link vertex into the trace would be monochromatic.

For either shore let $B$ be its row union and $Z=P-B$. Thus
$\alpha(J[Z])\le m$. Saturation means a bipartite subset of $Z$ hits
all tops and the minimum such size is $2m$. It implies the absence of
an independent outside transversal. Every such support $L$ splits into
classes $Y,V$ of size $m$ in **every** proper two-colouring. Hall gives
a perfect matching, since a subset of one class with too few neighbours
could be combined with the untouched other class to exceed $m$.
Use all four saturation hypotheses for the coupled statements below.
The labels persist across signs. The independent-set lists are separate.

**Capacity check.** On the direct sites of
[Seven §1](../../Private/Seven.md), triangle-freeness makes a site's
row together with its site neighbours independent. The degrees of
$y,v$ among the sites are three and four. Hence their rows have
$|Y|\le m,\ |V|\le m-1$. Their nonedge forces $Y\cup V$ to hit all
tops, and their edges to $x,z$ place it outside both current anchors.
This proves the bound $2m-1$ even for changed anchors. Saturation at
the old anchors only forbids keeping those anchors. In general the
exact cap test is
$|S|+\alpha(J[P-\bigcup_{s\in S}\mathrm{row}(s)])\le C$
for every independent site set $S$, by taking exactly those sites.

### Complete table of old independent C-sets

Use $i\ne j$ when both indices occur. Take **every** independent
exterior set of the stated size avoiding the union of rows listed.

| Exact boundary subset | Exterior size | Rows avoided |
| --- | --- | --- |
| $r$ | $b$ | none |
| $p$ | $b$ | $E$ |
| $r,c_i$ | $b-1$ | $D_i$ |
| $p,a_i$ | $b-1$ | $E,A_i$ |
| $p,c_i$ | $b-1$ | $E,D_i$ |
| $a_i,c_j$ | $b-1$ | $A_i,D_j$ |
| $r,c_0,c_1$ | $m$ | $D_0,D_1$ |
| $p,a_0,a_1$ | $m$ | $E,A_0,A_1$ |
| $p,c_0,c_1$ | $m$ | $E,D_0,D_1$ |
| $p,a_i,c_j$ | $m$ | $E,A_i,D_j$ |

The three disjoint boundary edges $rp,a_0c_0,a_1c_1$ bound occupancy
by three. The empty subset is too small. A singleton link vertex
would miss its own top test and two shore mates alone would miss
their joint near test. The remaining independent subsets give the
table. Conversely each listed choice gives an independent $C$-set.
A near trace on the mixed line $a_i,c_j$ meets $E$, or $p$ could join.

## 2. Two tests for a fixed extension

A new neighbourhood must be independent and hit all sets in the table.
This suffices since only sets taking the new vertex can grow. Define
$$
 T=H[P\cup\{c_0,c_1\}],\qquad
 U=H[(P-E)\cup\{a_0,a_1,c_0,c_1\}].
$$
Both have cap $b$ by adjoining $r,p$ respectively. Write $\mathcal B(K)$
for the independent $b$-sets of $K$.

* **Using $r$.** Seek a maximal independent set $I$ of $T$ hitting
  $\mathcal B(U)$ and all sets $\{c_j\}\cup K$ for the mixed near
  traces $K$ on $a_i,c_j$. The new neighbourhood is $\{r\}\cup I$.
  The $p$-maxima and the mixed line are exactly what remains.
  Enlarging $I$ in $T$ only helps.
* **Omitting $r$.** List independent transversals $I$ of
  $\mathcal B(T)$ in $T$, including nonmaximal ones. Each also hits the
  mixed line, since one may replace $a_i$ by $r$ in that line.
  If $I$ avoids $E$, use $\{p\}\cup I$. Otherwise $p$ is forbidden.
  Enlarge $I$ by every $a_i$ with $I$ avoiding $\{c_i\}\cup A_i$,
  and test the result against $\mathcal B(U)$. At most one such $a_i$
  is possible under saturation at the $a$ shore. Otherwise $I\cap P$
  would be an independent outside top transversal. After adding $a_i$
  the only possible misses in $U$ use $a_j$ with a near trace or
  $a_j,c_i$ with a lower trace, $j\ne i$, with the exclusions in the
  corresponding $p$ lines and avoidance of $I$.

These tests are exhaustive. In the second case the part in $T$ is
forced to hit $\mathcal B(T)$ by the $r$ lines, and only $p,a_0,a_1$
remain available. Thus **blockage is exactly failure of both tests**.

For the comparison, two different transversals in the second test
already give $N+1$ by the five-vertex construction of
[Transversals §1](../../DegreeThree/Transversals.md) over $T$ of
order $N-4$. Thus in an unrepaired case this test has at most one
input. If present it must meet $E$, be maximal independent and have
a private $b$-set at every point. Enlargement or deletion of a redundant
point would give two inputs. This uniqueness argument assumes comparison failure.

### Complete colour classes, cores and exchanges

Take the $c$ shore, $B=D_0\cup D_1$. For any independent $Y\subseteq Z$
the candidate $\{r,c_0,c_1\}\cup Y$ succeeds exactly when, with
$Q'=P-(Y\cup E)$, the three bounds hold
$$
 \alpha(J[Q'])\le b-1,\qquad
 \alpha(J[Q'-A_i])\le b-2\quad(i=0,1),\qquad
 \alpha(J[Q'-(A_0\cup A_1)])\le b-3.                 \tag{1}
$$
These are the $p$ lines with no $c$ vertices and zero, one or two
$a$ vertices. A full
colour class $Y$ makes this a maximum neighbourhood of size $C$.
If $E\subseteq Z$ and $|E|<m$, saturation **itself** supplies a
missed $p$ plus top for every such candidate, since $E\cup Y$ is
bipartite of size below $2m$. The same holds at $|E|=m$ unless
$E,Y$ are disjoint full classes of a transversal. Likewise
$\{p,a_0,a_1\}\cup Y$ for $Y$ independent outside the $a$ rows
and avoiding $E$ always misses $r$ plus a top.

One can test all completions retaining a fixed full $Y$ in the
first test. In $T$ the available extra points are $c_0,c_1$ and the
members of $B$ anticomplete to $Y$. There are no others since $Y$ is
maximum in $Z$. Among those members of $B$, at most one is exclusive
to each row (two could join $Y$ with the other $c$ vertex), at most
two belong to both, and two common points exclude every exclusive
by independence within a row. Thus at most three exterior points
remain, including the common core from §4. Test the maximal independent
subsets of these at most five points along with $Y$. Equivalently
discard the requirements already hit by $Y$ and project the others
onto the available labels. An empty projection excludes that $Y$.

For exchanges beyond full classes take any independent $X\subseteq T$,
including core points or a boundary vertex. For any flip class $Y$
start with $X\cup(Y-N_T(X))$ and complete maximally. Here is a
simultaneous sufficient test. Delete the requirements of the first
test hit by $X$. For a remaining requirement $R$ let $k_R$ count
components of $J[L]$ meeting $(R\cap L)-N_T(X)$. Drop $R$ if these
available points occur on both sides of even one component. If
$$
                         \sum_R 2^{-k_R}<1,
$$
some flip works, since independent uniform flips miss each remaining
requirement with probability $2^{-k_R}$. This applies in particular
to $X$ equal to the common core or any subset of it.

Finally let $x$ be any old vertex. For any independent $W$ at
distance at least three from $x$, the neighbourhood $N_H(x)\cup W$
is independent. A missed maximum must contain $x$ by maximality.
Thus blockage requires table witnesses through **every** $x$ avoiding
each such $W$. For instance at $a_i$ use $N_H(a_i)=\{r,c_i\}\cup A_i$
and $W\subseteq P-(N_J[A_i]\cup D_i)$. The only witnesses have
boundary $p,a_i$ or $a_i,c_j$ at the near rank, or $p,a_i,a_j$ or
$p,a_i,c_j$ at the lower rank. Use the same $W$ to exclude all four.
For any missed maximum $M$, every independent $S\subseteq F$ satisfies
$|M\cap N_H[S]|\ge |S|$ by replacement. Hall therefore matches each
such $S$ into the **same** $M$ by equality or adjacency. For a disjoint
maximum candidate this is a perfect matching along edges.

## 3. Three representatives even after dense additions

Here is a sufficient condition for a fixed extension which covers
all the planted examples. Only the three-rank conclusion of the
boundary table is needed. No saturation, extremality or liveness is
required in the lemma.

### Representative lemma

Let $n\to\infty$, $\eta=1/1000$ and $t=\lceil\eta n\rceil$.
In a triangle-free graph take $k\to\infty$ disjoint sets $R_i$
of size $(1+o(1))n$ uniformly. In the graph induced by their union
assume maximum degree at most $(1+o(1))n$. Assume the following.

1. Any $t$ points of one set and $t$ of a different set have an
   edge between them.
2. All but $o(k)$ indices $i$ may be used as starting indices.
   From such an $i$ into **every** $j\ne i$, each $S\subseteq R_i$
   with $|S|\le 3\eta n$ has at least $10|S|$ distinct neighbours
   in $R_j$.

For all sufficiently large parameters there is an independent set
taking three points from each $R_i$. The sets themselves need not be
independent.

**Finishing a partial choice.** Use $N$ for the open neighbourhood
in this lemma only. Suppose an independent set $F_0$ takes three
points of a starting set $R_i$ and optionally three from one more
set, and no others. Suppose every unrepresented set has
$$
 S_j=R_j-N(F_0),\qquad |S_j|\ge (9/4)\eta n .
$$
We can finish with a single open neighbourhood. For each remaining
$j$ let $X_j$ be the points of $R_i$ with at most two neighbours in
$S_j$. A uniform $t$-subset of $S_j$ misses the neighbours of each
such point with probability at least
$$
 \frac{(|S_j|-t)(|S_j|-t-1)}{|S_j|(|S_j|-1)}
 \ \ge\ 25/81-o(1).
$$
By condition 1 fewer than $t$ points can be missed. Taking expectations
gives $|X_j|<(7/2)\eta n$ for sufficiently large $n$.

Apply condition 2 to $\min(|X_j|,\lfloor3\eta n\rfloor)$ of these
points. At most two neighbours per point are in $S_j$, so at least
eight times the chosen number are in $R_j\cap N(F_0)$. Consequently
$$
 \sum_j |X_j|
 \le (7/48+o(1))\sum_j |R_j\cap N(F_0)|
 \le (7/8+o(1))n < |R_i|.
$$
Pick $x\in R_i$ outside the union of bad sets. Take three neighbours
of $x$ in each remaining $S_j$. They are jointly independent by
triangle-freeness and avoid all neighbours of $F_0$. The centre $x$
is used only to select these points.

**Forcing a dense pair if no triple starts.** Call a point of a
starting set $R_i$ heavy if it has at least $0.84n$ neighbours in
one other set. This target is unique by the degree bound. Call the
remaining points light. Suppose no independent triple of a starting
set permits the preceding finish. Then each starting set has only
$O(1)$ light points, uniformly.

Otherwise pass to a subsequence with an independent set $W$ of
light points in one $R_i$ of size tending to infinity. This follows
by taking a large open neighbourhood or greedily choosing in
bounded degree in the graph on the light points. Draw one uniform
random point of every other set, independently across sets. For
$w\in W$ put $d_j=|N(w)\cap R_j|/|R_j|$. Its probability of seeing
none of the draws is
$$
 \prod_{j\ne i}(1-d_j)\ \ge\ 0.16\cdot 0.84-o(1)=0.1344-o(1).
$$
Indeed $\sum d_j\le1+o(1)$ and $\max d_j\le0.84+o(1)$ uniformly.
Moving mass from a smaller positive entry to a larger one up to
the bound decreases the product, by expanding the two factors.
At the worst allowed total this leaves just two positive entries.

Let $Z_0$ be the proportion of $W$ seeing none of the draws.
The expected cube is at least $(0.1344-o(1))^3$ by convexity. This
is the probability that three uniform points of $W$ drawn with
replacement all see none of the draws. Repeated points cost at
most $3/|W|$. Since $0.1344^3>0.00225$, some distinct triple $F_0$
avoids all the draws with probability exceeding $0.00225$ by a
fixed positive margin. This probability is the product of the
fractions $|R_j-N(F_0)|/|R_j|$. Every factor is at least the product,
so all the required sets have size at least $0.00225n$ for large
$n$. This contradicts failure to start.

**Finishing with two triples.** From every heavy point of a starting
set count the edges to its target, directed outwards. This counts
at least $(0.84-o(1))kn^2$ incidences. Inside the union there are at most
$(0.5+o(1))kn^2$ edges altogether, so at least $(0.34-o(1))kn^2$
edges were counted in both directions. Let $H_{ij}\subseteq R_i$
be the heavy points targeting $j$, empty for nonstarting sources.
A pair of sets contributes at most $|H_{ij}||H_{ji}|$ doubly
counted edges. If each pair had a smaller side below $0.1n$, their
sum would be at most $0.1n\sum_{i,j}|H_{ij}|\le(0.1+o(1))kn^2$.
Thus both heavy sets have size at least $0.1n$ for some pair.

Choose three disjoint $t$-subsets on each of these two sides.
In a third set fewer than $t$ points miss any particular subset
by condition 1. One point therefore sees all six subsets. Choose
one neighbour in each. These six points form an independent $F_0$.
Each spends at least $0.84n$ of its degree on the partner set,
so together they exclude at most $(0.96+o(1))n$ points outside
the pair. Every remaining set retains at least $(0.04-o(1))n$
points. The opening argument finishes the proof.

### Consequence for the comparison

Suppose the $R_i$ lie in $P$ and every independent $C$-set contains
all but at most two points of some $R_i$. The representatives hit
every such set. Use them as the neighbourhood of one new vertex.
The result is triangle-free on $N+1$ vertices of cap $C$, with the
entire old side induced.

Apply this to the construction of [Obstruction §§2–5](../../Components/Obstruction.md).
Use the two bulk classes and the fillers of every other class as
the sets $R_i$. Their sizes are uniformly $n+o(n)$, since the path
pair count is $O(h^8)$, the ordinary target sizes at most $h^{18}$
and $n=h^{20}$. The number of ordinary classes grows at least as
a constant times $h^2$. All nonbulk sets are starting sets. Only
bulk targets are excluded from another class's external list.
Hence [Separation §1](../../Components/Separation.md) gives both
conditions. In the live case omit the additional class with no
fillers. The estimates apply on the surviving labels.

Any triangle-free supergraph of that **signed** exterior satisfying
the cap and boundary assumptions at the start of this note still
has the two expansion properties. The degree bound follows since
an open neighbourhood is independent and $C=n+o(n)$. Every $C$-set
has at least $b-2$ points in $P$, independent also in the old $J$.
The rank classification in Obstruction §4 therefore supplies the
required set missing at most two points. The same reasoning applies
separately at each signing and route covered by Live. Arbitrary
ambient edge additions can change marking and lose signed edges,
so mere containment of the old ambient graph would not justify this
application. More generally the two expansion conditions and the
stated concentration of maxima suffice without containment.

## 4. What saturation forces in an arbitrary comparison failure

Here fix **any** of the four orientations and **any** bipartite top
transversal $L\subseteq Z$. Put $Q=P-L$. Every $\ell\in L$ has a
private top $\{\ell\}\cup I_\ell$ with $I_\ell\subseteq Q$, since
deleting that point would leave a smaller bipartite support.
Consequently $\alpha(J[Q])=b-1$. Even if we select just one witness
per point, their common part
$$
                  D=\bigcap_{\ell\in L} I_\ell
$$
is anticomplete to $L$. Adding $D$ to a full class shows $|D|\le2$
and $D\subseteq B$. This also holds for the intersection of all
maxima of $J[Q]$.

### A coupled contact bound

At a link vertex $w$ let $R_s$ be its row on sign $s$, and let $B_s$
be the opposite shore's row union on that sign. Put $K_s=R_s\cap B_s$.
Every $K_s$ is nonempty, since otherwise $R_s$ is an independent
outside top transversal. It consists of common contacts on the
missing cross pair at $w$, by disjointness on the retained edge.
Both spokes to each such point are marked. The set is independent
even in the host, by K₄-freeness.

Write $\bar s$ for the other sign. In fact **at least one marked
exterior contact of colour $\bar s$ at $w$ lies outside $K_{\bar s}$**.
The ambient neighbourhood is safe by K₄-freeness, so its size is at
most $C$. Besides the root and two link neighbours, $w$ has at least
one exterior contact of each colour, giving $m=C-3\ge2$ and
$|R_s|\le m-1$. The set
$$
 (R_s-K_s)\ \cup\ (K_{\bar s}-B_s)
$$
is bipartite on sign $s$ outside $B_s$, of size below $2m$. Take a
top missing it. All its chosen contacts at $w$ are in $K_s$.
Trying to insert $r,w$ forces a triangle $wxy$ with $x\in K_s$
and $wy,xy$ opposite, as in [Split §3](../../Alternating/Split.md).
Indeed there is no bare contact, the triangle must have a chosen
edge, and two points of $K_s$ cannot form that triangle.

The point $y$ cannot see the other endpoint of the missing pair,
by K₄-freeness. If $y\in K_{\bar s}$ its spoke to the remaining
opposite vertex is marked $\bar s$, so $y\notin B_s$, contradicting
the avoided set. This proves the bound in both directions. In
particular each row has size at most $m-2$ and $C\ge7$.

There is a useful refinement for **every** independent
$W\subseteq P-B_s$. Since $|W|\le m$ and $|R_s-K_s|<m$, replacing
$K_{\bar s}-B_s$ by $W$ gives an actual top avoiding $W$ with an
opposite witness $wxy$ as above. For example, if $K_s=\{x\}$,
take all possible outside partners
$y$ of $x$ as $W$. They are common neighbours of $w,x$ and therefore
independent. The new witness must be in $B_s$, necessarily with a
chosen spoke to the retained opposite vertex and an opposite spoke
to $w$. This mixed contact is forced on an actual top.

### Exchanging closed neighbourhoods in Z

For nonempty independent $X\subseteq Z$ with $N_{J[Z]}(X)$ independent,
there is a single top $I$ with
$$
 I\cap N_{J[Z]}[X]=\varnothing,\qquad
 |I\cap B\cap N_J(X')|\ge |X'|\quad(X'\subseteq X).
$$
To see this, both parts of the closed neighbourhood have size at most
$m$. Equality in both would imply $Z=N_{J[Z]}[X]$ by maximality of
$X$, hence $Z=L$. This is impossible. Indeed $Q$ would then equal
$B$, of size at most $2(m-2)$ by the contact bound. But the
intersection and union of the private near sets have combined size
at least $2(b-1)$, as proved below, and the intersection has size
at most two. Thus the closed neighbourhood has size below $2m$.
Saturation gives $I$. Replacing its neighbours of $X'$ by $X'$
proves the simultaneous inequalities. In particular every point of
$Z$ has a neighbour in $B$ forced on a top avoiding its entire
closed neighbourhood in $Z$.

### A deficiency pays the comparison

**Theorem.** Under four-way saturation, if some independent $S\subseteq Q$ has
$|N_{J[Q]}(S)|<|S|$, there is a triangle-free graph of order
$N+1$ at cap $C$. More generally an isolated vertex of $J$ or
an independent pair in $J$ with at most two exterior neighbours
in total suffices.

For the order calculation use the [matching merge](../../Traces/Live.md)
as in [Credit §1](../../Folding/Credit.md). Blocks of caps $u,v$
gain $\min(u,v)$ vertices beyond their summed orders at cap $u+v$.
Pad a block below its cap with disjoint edges first. Match the
corresponding numbers of vertices of maximum independent sets and
add one independent new vertex per matched pair adjacent to the
two original open neighbourhoods. These neighbourhoods are
independent and avoid the matching endpoints. In an independent
set each new vertex can be replaced by an unused matched endpoint
in the original disjoint union. This proves the bound. Thus a
pentagon adds seven at cost two, and a pentagon first merged with
an edge gives an eight-vertex block adding eleven at cost three
here, since $C\ge7$. Restrict away any overshoot.

* If $x$ is isolated in $J$, retain one link vertex whose row
  omits $x$ (use the endpoints of a retained edge). This gives
  order $N-5$ at cap $b$ by the top test. Deleting the isolate
  leaves order $N-6$ at cap $C-2$. Add seven.
* For an independent exterior pair remove it and its at most two
  neighbours from $J$. The remainder has order at least $N-10$
  and cap $b-2=C-3$ by reinserting the pair. Add eleven.

Now choose a deficient $S$ inclusion-minimal, of size $s$. Its
neighbourhood in $Q$ has size $s-1$ by minimality. Every maximum
$M$ of $J[Q]$ contains $S$. Otherwise the proper subset $S\cap M$
has at least $|S\cap M|$ neighbours, all absent from $M$. At most
$s-1-|S\cap M|$ neighbours of $S$ are in $M$, so exchanging them
for $S-M$ gains a point. Thus $S\subseteq D$, giving $s\le2$ and
no neighbours in $L$. The singleton is isolated in $J$ and the
pair has only one neighbour there. This proves the theorem.

Consequently **in a comparison failure the unmatched-point parameter
of [Gadget §1](../../Components/Gadget.md) on $Q$ is zero** for
every saturated support. In particular $|Q|\ge2(b-1)$ by applying
expansion to a maximum, so $N\ge4C-4$. At equality a maximum in
each such $Q$ matches perfectly to its complement by Hall. This
does not say the induced graph is just a matching.

The bound can be applied even to a chosen list of private witnesses.
Writing $R=\bigcup_\ell I_\ell$, one has
$$
 |Q|\ \ge\ |R|+|N_J(D)|\ \ge\ 2(b-1)-|D|+|N_J(D)|.
$$
Indeed $D$ sees neither $R$ nor $L$. As the list grows, its union
gains at least as much as its intersection loses. For the next
maximum $I$, its part in the previous union together with the
previous intersection is independent in $Q$, proving the claim.
In particular $|D|=2$ forces at least three neighbours outside
the entire witness union in a failure.

### What the additive core would do on the unchanged side

For $B=D_0\cup D_1$ and $L=Y\sqcup V$ suppose $V\subseteq E$.
If two distinct points of $Q$ lie one in each $A_i$ and every
independent $I\subseteq Q$ misses at most $b-1-|I|$ of those two
points, then (1) holds. Indeed $Q'\subseteq Q$, both points occur
on every near set there and at least one occurs on every lower
trace. Thus $\{r,c_0,c_1\}\cup Y$ extends the unchanged side.
The unmatched points in Gadget have precisely this loss property.
The theorem explains why relying on a positive deficiency cannot
finish the general comparison. Merely belonging to the intersection
of all near sets does not give the additive loss on lower traces.

### A second comparison test independent of the row at p

For either choice of anchor shore, say $c_0,c_1$, (1) with $Q$
in place of $Q'$ suffices without any assumption on $E$. This is
the second path of [Boundary §4](../../Alternating/Boundary.md).
Keep the four link vertices with their matching and rows. Replace
$r,p$ by a three-vertex path. Both ends see $c_0,c_1$ and have
exterior rows $Y,V$ respectively. The middle sees only $a_0,a_1$
off the path. The graph is triangle-free by the row exclusions.
A $C$-set off the path has to use a mixed pair by §1, so any one
path vertex blocks it. Taking both ends leaves exactly $Q$ and
$a_0,a_1$ available, giving (1). Interchange shores for the other
orientation. In a failure, each $Q$ therefore contains a near
set missing one opposite row or a lower trace missing both.
The top test on $Q$ already passed. This move concerns a new
comparison graph and uses no new ambient safety assertion.

## 5. Using the one deleted vertex

Assume now that the actual host is $G$ on $F\cup\{u\}$. There
is no need to suppose the deletion live for the following tests.
They give a second precise obstruction in terms of the original
signs. Write $B_u$ for the bare neighbours of $u$ and $M_u$ for
its marked neighbours. In the link of $u$, bare neighbours are
isolated and the whole link is triangle-free.

### Simultaneous erasures inside the new neighbourhood

Choose $X\subseteq M_u$. In $H$ erase exactly the edges internal
to $X$, then attach the new vertex to $B_u\cup X$. This is
triangle-free. The following two families of clauses are **exact**
for this operation.

* For every original $C$-set $S$ in §1 missing $B_u$, take at
  least one point of $S\cap M_u$ in $X$.
* For every $D\subseteq M_u$ with $H[D]$ nonempty and having
  no isolated vertices, forbid $D\subseteq X$ if
  $$
           |D|+\alpha(H[F-N_H[D]])\ \ge\ C+1.                \tag{2}
  $$

An independent set using the new vertex avoids the erased endpoints,
so the positive clauses are exact for these sets. An old set of
size $C+1$ made independent has an original edge. Collect all
endpoints of its original edges as $D$. Its other points were
independent outside $N_H[D]$, proving (2). Conversely every
violation of a negative clause gives such an oversized set.
Here $|D|\le C$ by the safe degree bound. For the simpler fixed
extension replace the negative clauses by forbidding each edge
of $H[M_u]$. That tests fixed extensions using just link contacts.
The tests of §2 allow all of $F$.

There is a useful pair certificate for the erasure test.

* In each positive clause choose an **opposite edge** of the
  clause. It exists since adding $u$ to the original safe $S$
  must make a triangle, and its edge in $S$ cannot be chosen-sign.
* For each negative clause take $D$ together with $C+1-|D|$
  independent points witnessing (2). This set contains no bare
  edge. Any host triangle in it must use a chosen edge in $D$.
  It cannot be wholly in $D$, by K₄-freeness at $u$. Thus it
  has exactly one chosen edge $xy$ and two opposite edges to a
  third point **outside the link of $u$** (otherwise a K₄ with $u$). At least one such
  triangle exists by safety. Select its edge $xy$.

Force a hit on every selected positive edge and forbid taking
both ends of any selected negative edge. A solution pays the debt.
In particular any failure of the comparison forces **every** such
choice to be inconsistent on each sign. A positive edge sends an
excluded endpoint to an included other endpoint and a negative
edge sends an included endpoint to an excluded other endpoint.
Hence some vertex has both a path from inclusion to exclusion
and a path in the reverse direction, each an odd alternating walk.
This is the usual two-literal implication criterion. If there is
no such conflict, order the strongly connected components
topologically and choose the later component of each complementary
pair of literals. Complement-reversal of implications makes this
assignment consistent. The selected-edge test is sufficient.
The larger clauses above retain the exact quantifiers, including
collective erasures that single-edge criticality would miss.

### Extra pressure from saturation on actual tops

Suppose $ur$ is absent or marked. Write $T_u=N_G(u)\cap P$.
Fix an orientation with $T_u\subseteq Z$ and $|T_u|<2m$.
The size bound follows here from $|T_u|\le C=m+3$ and $C\ge7$.
For **every** $J$-independent $X\subseteq T_u$, the following
residual system is impossible on $T_u-X$.

1. Select a $J$-independent set $Y$.
2. Hit with $Y$ every opposite edge still present there that occurs
   in a top missing the bare $u$-contacts in $P$.

Indeed $X\cup Y$ together with the bare contacts is bipartite,
since those contacts are isolated inside the link. Saturation gives
an actual top missing the union. Adding $r$ gives a safe $C$-set.
Adding $u$ now forces an opposite edge inside that top in
$T_u-(X\cup Y)$, since $r$ has no exterior contacts. This contradicts
the second rule. For example, when $T_u\subseteq Z$, the graph
$G[T_u]$ cannot be three-colourable. Delete one independent
colour class and use a second to cover every
edge between the two remaining classes. More generally if only the
bare exterior contacts lie in $Z$, take $X,Y$ in $T_u\cap Z$ and
pin $T_u-Z$ out of $Y$. The same impossibility holds with the size
and $ur$ assumptions retained. No such pin argument is claimed when
a bare contact lies outside $Z$.

## 6. Residual question and scope

For **fixed blockage** the outstanding feasibility problem is a
common capped host and signing with four saturated supports for which,
on each side, every maximal independent $I$ of $T$ misses a requirement
of the first test in §2 and every independent transversal of $\mathcal B(T)$
fails the second test. Section 3 excludes the concentrated, expanding
family even with dense additions. Outside that family the signs may
have completely different misses. The automatic misses after (1) explain why
testing only full
classes on their original shore can yield no information about
neighbourhoods using other contacts.

For a **failure of the comparison** one additionally needs at most
one independent transversal per $T$, zero independent-set deficiency on every
$Q$, all the opposite-row residual witnesses of §4 and, for a genuine
single deletion, the two simultaneous-erasure obstructions of §5.
These extra tests are necessary conditions. No realization or
contradiction for their conjunction is proved here.

All results apply per signing. A comparison needs one success.
A failure of arbitrary comparison would have to survive every
available good terminal signing, including reversal of the two
spoke shores. No claim that a specified blockage survives this
reversal or a different live deletion is used. A spanning subgraph
trimmed at cap $C$ remains triangle-free and capped. Its new
independent sets need not be ambient-safe, and the original boundary,
row, marking and support arguments are not transferred to it.

Finally, writing $M(c)$ for maximum triangle-free order at cap $c$,
an unrestricted failure at debt one would imply $N=M(C)$ by restriction
and $M(C)-M(b)\le4$ from $T$. There is no first-counterexample
assumption in the proofs. Discarding even the signed geometry and
paying for every abstract adjacent degree-two obstruction of
[Folding/Critical §4](../../Folding/Critical.md) would already be
equivalent to $M(b+1)\ge M(b)+4$. That stronger gap is not an input
here, and a gap of four alone would still allow the order of $T$
to be extremal.
