# 98 · Spending the marks lost in a repair

**Cost nine, four roots.** In a least-cap failure of the $K_4$-free
comparison, minimize the number of marked edges at order $n=M(C)+1$
among **all** failures at that cap and order. Suppose the marked graph
of this minimizer $G$ is connected and spanning. Take **any induced**
$R$ of order $n-9$ and intrinsic safe cap at most $C-2$, including
every such output of the two-centre return in 79. In $R$ take **any**
intrinsically safe four-set $P$. Delete $X$ containing all its exterior
multiple contacts, $x=|X|$, and put $T=R-(P\cup X)$.

* $x\ge2$. For $x=2$ at least **28** marked root contacts must survive
  the joint erasures below. For $x=3$ at least **23** must survive.
* In particular count, in each row $U_i=N_R(x_i)\cap T$, only vertices
  in nonbipartite components of the graph on $U_i$ whose edges have a
  common neighbour **in $T$**. Even this count must reach the indicated
  floor. If it falls short, that actual remainder is excluded.
* There is a stronger test for each number $r$ of surviving roots.
  Here $k$ is the total number of marked root spokes after any terminal
  sequence in §3. A zero row means no marked spokes, and $r=0$ is
  impossible.

| $x$ | Surplus $s$ | $r=1$ | $r=2$ | $r=3$ | $r=4$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 51 | 32 | 28 | 31 |
| 3 | 0 | 28 | 26 | 24 | 23 |

These are necessary lower bounds on $k$, with no assertion of sharpness.
For example, at $x=3$ four supported pentagons with at most two more
vertices in odd components are impossible, even with arbitrarily many
contacts elsewhere. At $x=2$ even four seven-vertex odd components
(one per row) are impossible. If all four rows survive, the
bound of 31 applies. Otherwise at most 21 contacts survive.

[Density.md](Density.md) proves the loss bounds on original marks.
[Checks.md](Checks.md) gives the pins, reproduction and scope of
[check.py](check.py) and [Trim98.lean](Trim98.lean).

## 1. Site construction and the exact count

Edges in a triangle are marked, others bare. Safety forbids bare
edges and triangles. $S$ denotes maximum safe size and $\mu$ counts
marked edges. Each graph uses its own markings. Intrinsic safety on
an induced restriction implies safety on the original graph because
old bare edges and triangles on the selected vertices persist.
Write $M(q)=R(3,q+1)-1$ with $M(0)=0$. The least failing cap satisfies
$C\ge12$ by [94 §1](../94-synthesis/Bridge.md). We use smaller-cap
comparison only for order. There is no secondary choice on bare edges.

More generally take $R$ of order $n-L$ with $S(R)\le C-j$,
$j=1,2$, and $P=\{x_1,\ldots,x_t\}$ as above. Put
$D=V(G)\setminus T$, so $|D|=L+t+x$. The rows are disjoint and
triangle-free, the latter because $G$ is $K_4$-free. Use the sites of
[94 §5](../94-synthesis/Bridge.md) with $h=j$ and

$$
g_1(t)=t+2\ (t\ge1),\qquad g_2(3)=10,\quad
g_2(4)=12,\quad g_2(t)=2t+3\ (t\ge5).
$$

The site graph is triangle-free on $t+g_j(t)$ vertices. There are
$j+1$ independent copies in group $i$ with row $U_i$. Other sites
have empty rows. The empty sites and any $p$ groups together have
independence number at most $p+j$. We recall the constructions to
specify the input precisely.

* At one, take two shores with one empty site and one copy per group
  on each. Include all cross edges except between group mates. The
  restricted shores have a perfect matching by cyclic shift, using the
  empty edge alone for zero groups.
* At two for three or four groups use the two disjoint empty edges and
  group matchings of [93 §1](https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md#1-restoring-independent-labels).
  For five or more use three empty sites numbered modulo three with just
  edge $01$, each joined to its index in every group. Match each
  earlier group to each later one by adding one modulo three.
  Two successive shifts cannot equal one shift. In both constructions
  each two groups are perfectly matched. A whole triple excludes all
  other groups, otherwise at most one double is possible. One empty
  point blocks triples and two independent empty points leave at most
  one choice per group, as verified in 93.

For clarity form the **single-root graph** $H_0$ on $T\cup P$ by
taking $G[T]$ and just the root spokes to the full rows. The roots are
independent here. Its safe sets are safe in $R$. The deleted root-root
edges were marked in $R$, no triangle lies in $P$, and a point of
$T$ cannot see two roots. No bare edge of $R$ between retained labels
was erased.

Now take any spanning edge subgraph $H$ of $H_0$ in which every safe
set is safe in $H_0$. Install the sites, using the old graph and root
rows of $H$. Adjacent sites have disjoint rows, so site edges stay
bare. There is no $K_4$, since also each row is triangle-free. Project
a safe set to its old part and one root per used group. The projection
is safe in $H$. Every old-old edge has exactly its status in $H$ since
each root has a copy, every spoke has its status there too, and a
triangle through a projected root would occur through a selected copy.
Thus the output has safe cap at most $C-j+j=C$. Its order is
$N=n+s$ with $s=g_j(t)-L-x$. We consider $s\ge0$.

**Exact ledger.** For the full output $J$ let $M_T$ be the marked
edge set of $G[T]$, $E_i=E(G[U_i])$, and $v_i$ the number of
nonisolates in $G[U_i]$. The only possible witnesses for an old edge
are old common neighbours or a copy seeing both ends. The only witnesses
for a spoke are adjacent contacts of that same row. Consequently

$$
 \mu(J)=\left|M_T\cup\bigcup_i E_i\right|+(j+1)\sum_i v_i .
$$

A bipartite link component at a copy can be stripped by keeping one
shore as bare contacts and erasing the opposite spokes. Keep isolates.
Every lost triangle has a retained spoke now bare and no old bare edge
is lost. Hence every safe selection after the step was safe before.
Apply this at every copy, with either choice of shore. Other copies'
links are unchanged. Write $W_i$ for the union of the remaining
nonbipartite components, $\sigma_i=|W_i|$, $\sigma=\sum_i\sigma_i$,
and $E_i^*=E(G[W_i])$. Then the exact count becomes

$$
  \left|M_T\cup\bigcup_i E_i^*\right|+(j+1)\sigma.
$$

In particular the old cost is a **union**, even if many copies support
one edge. Let $m_G(D)$ count original marks meeting $D$ and let $d$
count original marks on $T$ outside that union. The net change from
$G$ is $(j+1)\sigma-m_G(D)-d$. The same formulas apply to an edited
$H$ using its actual old graph and rows. Equivalently before trimming
the count is $\mu(H)+j k$ for $k$ marked root spokes in $H$.

**Uniform versus deliberate trimming.** For any such order-$N$ output
$F$, a marked edge with $c$ common neighbours contributes

$$
 \frac{\binom{N-2}{s}-\binom{N-2-c}{s-c}}{\binom Ns}
$$

to the expectation after a uniform $s$-deletion. Count deletions
missing both endpoints, then subtract those also removing all witnesses.
Impossible binomials are zero. Sum over marks. For a deterministic
deletion $Z$ the exact loss is the number of marks meeting $Z$ plus
the number disjoint from $Z$ with **all** witnesses in $Z$. Thus the
best deliberate loss is at least the mean loss and at least every
explicit loss below. One can attain at least the mean by successively
choosing a vertex minimizing the conditional expectation.

Every remaining graph has order $n$ and cap at most $C$. Only now
does a mean strictly below $\mu(G)$ contradict minimality. Equality
of the mean forces equality for every trim, and any further strict
erasure on one of them suffices. For $s=0$ the formula gives the
unchanged count. For $s=1$ the uniform loss is
$(2\mu(F)+\#\{e:c_e=1\})/N$, whereas deleting a specified point
collects its own marked degree and all opposite edges supported by it
alone.

## 2. The proposed estimate

A partial signing assigns either sign to some marked edges and splits
every triangle containing an assignment. Erase positive edges. Every
negative edge becomes bare, so each destroyed triangle contains a
new bare pair. All old bare edges survive. Thus no new safe set occurs.
Every nonempty signing of this kind loses marks. Minimum marks at
order $n$ forbids it in $G$. In particular the graph of marked edges
is rigid in the sense of [Density §1](Density.md). Its connectivity
and spanning property are assumed only for the original host.

There are at least five **thick** spokes at every original vertex.
Two one-triangle edges in the same triangle would admit opposite signs.
Thus every marked point has a thick spoke. On the thick spokes at a
vertex use the link keeping just thick opposite edges. A bipartite
component could be signed by its shores, completing each remaining
touched triangle on its unique thin side, usable only there. Hence
the link has an odd cycle of length at least five. This is the argument
of 78 §2. In particular marked degree is at least five.

Each $\sigma_i$ is zero or at least five. Its spokes in $G$ are
original marks across $D,T$ and count towards the degree of $x_i$.
Hence, with $B=\sum_i(\sigma_i-5)_+$,

$$
  2m_G(D)=\sum_{v\in D}d_{\rm mark}(v)+|\partial_{\rm mark}D|
             \ge5|D|+B+\sigma .
$$

For $0\le s\le j+1$ remove $s$ copies in a heaviest group.
For $s=j+1$ also count $u$ old edges inside $W_i$ of that row without a witness
in $T$, which now become bare. Otherwise put $u=0$. Minimality gives

$$
 (2j+1)\sigma-2s\max_i\sigma_i
 \ \ge\ 5|D|+B+2d+2u . \tag{1}
$$

For larger $s$ take as many heaviest copies as available, crediting
unsupported old edges in each exhausted group once. This argument
never needs optimality of the chosen trim.

At $j=2,L=9,t=4$, using just $d,u\ge0$, put
$w=\#\{i:\sigma_i>0\}$ so $B=\sigma-5w$. Then
$4\sigma-2(3-x)\max\sigma_i\ge5(13+x-w)$.
For each $w=1,\ldots,4$ use
$\max\sigma_i\ge\lceil\sigma/w\rceil$ and $\sigma\ge5w$.
The minima and arithmetic examples are

| $x$ | $s$ | Minimum in (1) dropping $d,u$ | Sorted example |
|---:|---:|---:|---|
| 0 | 3 | 20 | 5,5,5,5 |
| 1 | 2 | 20 | 5,5,5,5 |
| 2 | 1 | 18 | 0,6,6,6 |
| 3 | 0 | 17 | 0,5,5,7 |

Only the cases $x=2,3$ need the new argument.
Indeed using one rank on this same remainder produces cap $C-1$
and order $n-9-x+6$. Comparison at $C-1$ and $\Delta(C)\ge4$
give $x\ge2$ independently of any marked count.

## 3. A reusable joint erasure and trimming lemma

Work on $H_0$ first. Any sequence of partial-signing erasures is
allowed. A signing on this graph also lifts to the expanded site graph
by assigning every copy of a spoke the original sign. Each mixed
triangle is a copy of an old one, so these simultaneous changes preserve
safety in the direction proved in §2. They can be more effective than
independent decisions at each copy.

**A cheap first step.** In each full row retain for the link test
only edges with a witness in $T$, making a graph $B_i$ on $U_i$.
Sign spokes to every bipartite component of $B_i$ by its shores,
leaving originally isolated spokes of the full row alone. A singleton
of $B_i$ with a nonisolated full spoke gets either sign. An unsupported
row edge, meaning one without a witness in $T$, belongs to just one
triangle in $H_0$ because the rows are disjoint. If that triangle
is touched and lacks one sign, give the edge the missing sign.
This completes a partial splitting. After the erasure the marked
spokes are exactly the vertices of nonbipartite components of $B_i$.
All these vertices still have incident supported row edges. The
other assigned spokes were erased or became bare. No triangle of
$G[T]$ was changed. Beyond its marks, the only marked old edges are
unsupported row edges with both endpoints in the surviving vertices
of their row. This proof also works after the ordinary bipartite
stripping in §1 on the single-root graph, using the then current rows.

Continue with any partial signings until none remain. This terminates
by strict mark loss. Call the result $H$, with $k_i$ marked spokes at
$x_i$, $k=\sum_i k_i$, $r=\#\{i:k_i>0\}$. Every nontrivial component
of the **marked** graph is rigid, even though no
minimality of $H$ was assumed. Thus $k_i=0$ or $k_i\ge5$, and
$k_i\le\sigma_i$. For the cheap first step the supported counts
in the theorem also bound the $k_i$ from above.

Let $A=D\setminus\{x_i:k_i>0\}$, $a=L+x+t-r$, and
$\lambda=\mu(G)-\mu(H)$. The marks meeting $A$ all disappeared.
Exactly

$$
 \lambda=m_G(A)+d_H+
  \bigl(\#\{\text{original marked spokes from active roots to }T\}-k\bigr)
  +e_P ,
$$

where $d_H$ counts original marks inside $T$ now absent or bare and
$e_P$ counts original marks joining two active roots. All terms are
disjoint. In particular $\lambda\ge m_G(A)$.
If $r=0$ the output loses marks since $G$ is spanning and $L>0$.
Here $L>0$ follows already from smaller-cap order and $n=M(C)+1$.

**Lemma (all surplus sizes).** Choose any $Y\subseteq T$ with
$|Y|\le s$. Restrict $H$ off $Y$ and perform any further erasures
as above, obtaining $H'$ with $k'_i$ marked spokes and sum $k'$.
Write $\ell=\mu(H)-\mu(H')$, including the marks that lose their
last support. Expand $H'$ and delete $s-|Y|$ sites. If $c_i$
copies of group $i$ are removed, put

$$
 z=\sum_i c_i k'_i+
     \sum_{i:c_i=j+1}
       \#\{\text{edges of the current row with no old witness in }H'\}.
$$

Then necessarily

$$
 \boxed{\lambda+\ell+j(k-k')+z\ \le\ jk.} \tag{2}
$$

Indeed the safe-set projection still works into $H$, by restriction
and erasure. Each site deletion loses its marked spokes. The only
additional marks lost are the indicated row edges when the last copy
goes, counted once by disjointness. Before site deletions there were
$\mu(H')+jk'$ marks. The final order is exactly $n$. Apply minimum
marks there to obtain (2). Further stripping at order $n$ can only
increase the debit. In particular equality requires rigidity of every
nontrivial marked component of the final graph. If the chosen number
of site deletions is unavailable, use a larger $Y$ or the general
vertex deletion rule of §1.

At $s=0$ there is no trimming credit. The exact test is
$jk\ge\lambda$, with all demotions still counted. At positive
surplus one may compare all the above losses with the expectation
on the same untrimmed output. For example if $s=1$ and a single old
point kills a whole nonbipartite component on $v$ contacts of one
root, the loss is at least $(j+1)v$ plus the deleted point's marked
edges off that root. Indeed after restriction its remaining part is
bipartite and strips at all copies. More generally this applies
simultaneously to components made bipartite by $Y$, including when
old witnesses vanish and the supported-link test suffices. This is
a restriction on the *same* choice of $Y$ for all rows.

## 4. One old deletion at two ranks

Here $j=2$ and one deletion is available. We give two uniform lower
bounds on $\ell+2(k-k')$ in (2) for a suitable single old contact.
All degrees and links below are in the marked graph of the rigid
components of $H$. Bare edges belong to no triangle and play no part.

**Five through seven spokes cost at least 20.** A nonbipartite link
of order at most seven has a vertex whose removal leaves it bipartite.
For a chordless seven-cycle this is immediate. Otherwise take a
five-cycle. With at most one extra vertex, or two nonadjacent extras,
delete a cycle vertex avoiding the middle of the two-edge path
between the two contacts of each extra having two contacts. On the
remaining path the contacts of each extra have the same colour.
For adjacent extras their cycle contacts are disjoint independent
sets. Extend these to disjoint independent pairs. A singleton has
two consecutive candidate partners and the other independent set
cannot block both. An empty set has an independent pair available
among at least three cycle points. Up to symmetry the two pairs are
$\{0,2\},\{1,3\}$ in cyclic order. Delete 4 and colour the path
alternately, extending to the extras.

Delete such a contact $y$ and strip the row. At least $3k_i+d(y)-1$
marks are saved. This is at least 20 unless $k_i=5$ and $d(y)=5$.
That exception is impossible, since deleting a degree-five point
preserves rigidity by [Density §1](Density.md) and an adjacent
degree-five point would be left with degree four.

**Through nine spokes the cost is at least 10.** Fix a root $p$
with $5\le k_i\le9$ and its marked link $F$. For a contact $y$
delete it and strip to a rigid marked graph. The debit is at least
$d(y)+2$ and gains another three for each additional lost root spoke.
Suppose every such debit is below ten. Then all contacts have degree
at most seven, and no other root spoke disappears. In particular $F$
has minimum degree at least two, since a leaf loses its spoke on
deleting its neighbour. For each $z\in F$ write $B$ for the link
at $z$ in the marked graph. For **each** $y\in N_F(z)=N_B(p)$
the graph $B-y$ must still be nonbipartite. Otherwise $pz$ cannot
survive in a rigid component after deleting $y$, since its remaining
link at $z$ is a subgraph of $B-y$.

We classify the possibilities with $|B|\le7$. Set $q=d_B(p)$.
We have $q\ge2$. A triangle-free nonbipartite graph through order
six is a five-cycle with at most one extra vertex, so $q\le4$
by considering $B-y$.

* If $q=2$, deleting either neighbour leaves $p$ a leaf, so the
  other five points must form a five-cycle. Consequently both
  neighbours of $p$ have degree three in $B$.
* If $q=3$, deleting one neighbour leaves a five-cycle through
  $p$. Indeed if the cycle misses $p$, its two contacts are
  nonconsecutive on the cycle and $p$ can replace their middle
  point. Thus any two neighbours of $p$ must be joined by a
  three-edge path with its two internal vertices outside $N_B[p]$,
  by triangle freedom. There are at most three such outside vertices.
  All their edges share a centre if there are any. The outside
  neighbours of each of the three contacts form an independent set.
  Two of these sets either both contain the centre or both miss it,
  so their union is independent, contradicting the required path.
* If $q=4$, each $B-y$ has six points with $p$ of degree three.
  It is a five-cycle with a duplicated vertex or an added leaf.
  More directly, there are just two points outside $N_B[p]$ in $B$.
  They must be adjacent, since otherwise $B$ is bipartite. Each
  neighbour of $p$ sees at most one of them, so has degree at most
  two in $B$.

Across an edge $zy$ of $F$ the number of common tips is the same
at both ends. Thus the degree-two and degree-four types cannot mix.
A component of degree two is an odd cycle and strips completely
upon one deletion. A component of degree four is impossible on at
most nine vertices. For a shortest odd cycle of length $l$, the
$4l$ incidences at the cycle vertices are at most
$2l+2(9-l)=18$. Indeed an outside point can see at most two cycle
points. Three or more contacts give cyclic gaps at least two with
an odd gap of length at most $l-4$, producing a shorter odd cycle.
This contradiction proves the ten-mark debit.

## 5. Consequences for comparison

For $x=3$ use $2k\ge f(16-r)$ in (2). For $x=2$ write
$K=\max k_i$. We have $2k\ge f(15-r)+K$ by deleting a copy.
For $r=1,2$ this gives 51 and 32. For $r=3$ the lower bound is
$45+K$ on $2k$. If $k\le27$ the smallest row has size at most
nine and §4 gives $2k\ge45+10$, impossible. For $r=4$ either
$k\ge32$ or there is a row of size at most seven, giving
$2k\ge41+20$. This proves the opening table. The row counts refer
to one joint erasure, and all alternative deletions test that same
output. For example at $x=3,k=23$ all four roots survive and
$\lambda\le46$, leaving at most **one** loss beyond $f(12)=45$.

For comparison, these exclusions concern an actual induced remainder,
without requiring it to be signable or itself optimized. At cost nine
smaller-cap induction also forces $|R|=M(C-2)$ and $\Delta_2(C)=8$.
The conclusions apply to any successful choice of a full hit and
covers in [79 §2](https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md#2-two-endpoints)
with that loss. No bound of nine on the unrestricted two-step gain
is used.

**First unresolved implication and hand-off to 111.** We do not
force a cost-nine return, or even on one such remainder a four-set
with $x\le3$ violating the tests. For each valid return retain its
actual marks. Test supported odd components first. For $x=2$ try
each old contact deletion on the same stripped graph, retaining
last witnesses and the full $\lambda$. For $x=3$ use the zero-surplus
ledger directly, in particular the one-loss restriction at 23.
The unrestricted comparison and the general spanning case remain open.
