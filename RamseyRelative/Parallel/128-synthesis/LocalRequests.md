# A Ramsey gain from small legal requests

A large jointly legal set is unnecessary. With $b$ independent
labels having disjoint neighbourhoods, a positive density of
legal **triples** already yields a superlinear order gain.
There can be no legal four-set. More generally, for fixed $s\ge3$
the gain at positive density is
$$
                 \Omega_s(b^{2-2/s}/\log^2 b),
$$
with the constant also depending on the density. No deficit
through any label is needed. Section 4 gives a consequence for
**every** balanced partition of an independent set in an actual
maximum-order graph.

The key choice is to assign each site its own request. Only sites
adjacent in the template must avoid each other's rows. Only sites
selected together need distinct representatives. We use the
[request construction](RecoveryLayers.md) and the sequential
conditioning of [OverlapPlacement](OverlapPlacement.md).

## 1. Finite selection theorem

In a four-clique-free graph $H$ of safe cap $C$, a safe selection
excludes triangles and edges without tips. Take independent labels
$P$, $|P|=b$, and a distribution on nonempty requests $A\subseteq P$.
Require $R_A=N_H(A)$ safe, with each bare neighbour of any member
of $A$ isolated in $H[R_A]$. Each request must obey this on its own.
Individual label rows may overlap. Suppose every safe selection
meeting $P$ has size at most $C-a$, where $a\ge0$ can be zero.

Let $J$ be triangle-free of order $m$, independence at most $t$
and maximum degree $\Delta$. Let $u_j$ count its independent
$j$-sets. For an independent draw $A$ put
$$
 \beta=\max_{B\text{ in support}}\Pr(R_A\cap R_B\ne\varnothing),
 \quad \eta=1-\Delta\beta,\quad
 \rho_x=\max_{X\subseteq P,\ |X|=x}\Pr(A\subseteq X).
$$
Suppose $t\le a+b$, $\eta>0$ and
$$
          \boxed{\sum_{j=a+1}^t u_j\binom b{j-a-1}
                    (\rho_{j-a-1}/\eta)^j<1.}                    \tag{1}
$$
Then an order gain $m-b$ at cap $C$ is possible.

**Proof.** In any order assign a request to each position,
conditioning the draw on disjointness from the rows already
assigned to neighbours. The allowed probability is at least
$\eta$. For fixed $j$ positions, the probability that every
request lies in a fixed $x$-set is at most $(\rho_x/\eta)^j$
by successive conditioning, even with other positions interleaved.
Thus (1) gives one installation in which every independent
nonempty $U$ sees at least $|U|-a$ different labels. Indeed a
failure has all its labels inside some $(|U|-a-1)$-set.

Remove $P$, keep the induced exterior and install $J$ with each
position adjacent to its assigned row. Template edges are bare,
there is no four-clique, and no formerly bare exterior edge
acquires support. Thus the exterior part $T$ of a safe output
selection is safe in $H$. The selected positions $U$ are
independent. When nonempty, the union $I$ of their requests is
nonempty. All of $I$ can join $T$ in $H$. A bare blocker would
hit a selected row isolate and a selected opposite pair would
complete a triangle with its site. No conflict uses two labels.
Hence $|T|+|U|\le |T|+|I|+a\le C$. An empty $U$ needs no return.

## 2. Counting legal sets

Let $M(t)$ be the maximum triangle-free order at independence
at most $t$. Take $m=M(t)$ with $1\le t\le b$, and uniform
requests among $N$ legal $s$-sets, $2\le s\le b$. Put $D$ equal
to the maximum number of requests whose rows intersect a given
request row, counting itself when applicable. The following
suffices even at $a=0$:
$$
               N>tD+\frac{2e^2}{s!}\,m b\,t^{s-2}.               \tag{2}
$$
Indeed $\Delta\le t$, $\eta N\ge N-tD$, and
$\rho_{j-1}\le j^s/(s!N)$. Use
$u_j\le(em/j)^j$ and $\binom b{j-1}\le(eb/j)^j$ (the latter
also follows from the binomial expansion at $j/b$).
The resulting geometric ratio is strictly below $1/2$, so the sum is below one.

If the intersection graph of the individual rows has maximum
degree $d$, then $D\le s(d+1)\binom{b-1}{s-1}$ by charging an
intersecting row to a label. For a remainder of order $L(C)-q$
at maximum possible order $L(C)$ before deletion, $M(t)>q+b$
therefore forces the reverse weak inequality in (2). All tests
are made after the same deletion.

Suppose $N\ge\epsilon b^s$ and $d\le K b^{1/s}$ for fixed
$\epsilon>0,K\ge0,s\ge3$. Set $t=\lfloor c b^{1-1/s}\rfloor$.
Since $M(t)\le(t+1)(t+2)/2$ by removing a closed neighbourhood
and inducting, (2) holds for sufficiently small fixed $c>0$
depending only on $s,\epsilon,K$ and sufficiently large $b$.
The elementary lower bound in Section 3 gives
$$
                q\ge M(t)-b=\Omega_{s,\epsilon,K}
                              (b^{2-2/s}/\log^2 b).               \tag{3}
$$
This applies also to an arbitrary host as a lower bound on
attainable gain, omitting the reference to $q$.

## 3. Self-contained growth estimate

For completeness $M(t)=\Omega(t^2/\log^2 t)$ suffices. Use
$n=\lfloor10^{-6}t^2/\log^2 t\rfloor$ vertices and independent
edge probability $z=10\log t/t$ for sufficiently large $t$,
with natural logs. Bad events are triangles and independent
$t$-sets. Give them weights $x=2z^3$ and $y=t^{-2t}$ respectively.
Events sharing an edge variable are neighbours.

We use the elementary local lemma criterion
$\Pr(E)\le w_E\prod_{F\sim E}(1-w_F)$. Indeed, by induction
on the size of a conditioning list, the probability of $E$
given avoidance of listed other events is at most $w_E$.
Condition first on the nonneighbours, which jointly use disjoint
variables from $E$, and bound the probability of avoiding the
remaining neighbours below by the product using shorter lists.
The empty list starts the induction, and the same product rule
gives positive probability of avoiding the whole family.

A triangle meets at most $3n$ triangle events and at most $n^t$
set events, so the product is $1-o(1)$ since $nx=o(1)$ and
$n^ty=o(1)$. Its probability is $x/2$. A set event meets at most
$t^2 n$ triangles and $n^t$ set events. Its product is at least
$\exp(-2t^2nx-2n^ty)\ge t^{-t}$ for large $t$, using
$t^2nx\le0.002t\log t$. Its probability is at most
$\exp(-z\binom t2)=t^{-5(t-1)}\le y t^{-t}$. This proves the bound.

## 4. Short paths in every balanced partition

In any maximum-order $G$ at safe cap $C$, take any independent
$b$-set $P$ split into $s$ equal parts, for fixed $s\ge3$.
Consider the following paths with interiors outside $P$:

* all length-two paths between distinct labels,
* length-three paths between labels in **different** parts.

There are $\Omega_s(b^{2-2/s}/\log^2 b)$ paths with pairwise
disjoint interiors, as $b$ grows. Endpoints may repeat.

Indeed delete a minimum set of exterior vertices hitting the
interiors. Now label rows are pairwise disjoint. Rows from
different parts are anticomplete, so all $(b/s)^s$ transversals
are legal by the surviving label tips. Within a part there is
no length-three restriction at all. Apply (3) at zero deficit.
The interiors of a maximal disjoint packing form a hitting set
of size at most twice the packing size, proving the claim.

More generally one may leave length-two contacts if their
intersection graph has maximum degree at most $K b^{1/s}$.
In the surviving graph it suffices to eliminate all edges
between rows from different parts and make every transversal
legal. The same deletion price follows directly from (3).

### Many parts

The path result has a nearly quadratic form. Put
$s=\lceil2\log b/\log\log b\rceil$ for sufficiently large $b$.
Allow any partition with largest part at most $b/(2s)$.
The same types of paths have an internally disjoint packing of size
$$
                \Omega\left(\frac{b^2(\log\log b)^2}
                                    {\log^4 b}\right).             \tag{4}
$$

After the same hitting deletion, group whole parts greedily until
each group has at least $b/(2s)$ labels. Each completed group
has at most $b/s$, so one can form $s$ groups. Retain exactly
$r=\lfloor b/(2s)\rfloor$ labels in each, opening only these
$b'=sr$ vertices. The omitted labels remain in the exterior.
The retained labels have disjoint rows and every transversal is
legal.

Take $t=\lfloor r/2\rfloor$, $m=M(t)$. At each position of
the template choose independently within each group, uniformly
avoiding the labels used by earlier neighbours. Each group
offers at least $r-t$ choices. For a fixed set of $j-1$ labels,
the conditional probability of containment of a request is at most
$((j-1)/(s(r-t)))^s$ by the arithmetic-geometric mean inequality.
Repeating the union bound of Section 1, the $j$th term is at most
$$
  \left(\frac{e^2 m b'}{j^2}
                   \left(\frac{j}{s(r-t)}\right)^s\right)^j .
$$
The base is largest at $j=t$ and its value there is $O(b/s^s)=o(1)$
since $s\log s=(2+o(1))\log b$. Thus the same gain argument
forces at least $M(t)-b'$ deleted points. Section 3 and the
factor-two packing argument give (4).

## 5. The gap from a single jointly legal group

Partition $b$ independent labels equally into $s$ parts. Give
each a private pendant. For every same-part pair $i,j$ add a
private path $i,x,y,j$ with new interiors. There are no other
edges. This triangle-free graph has independent disjoint rows,
meaning that each row is independent and the rows are disjoint.
Its cap is $b$ plus the number of added paths by the pendant
and middle edges, attained without labels. A group is legal
exactly when it uses at most one label per part. All transversals
are legal and no group has size $s+1$. Even the sum of separate
Ramsey gains over a partition into legal groups is $O_s(b)$.
Section 2 attains superlinear gain on the very same opening.

The example is below extremal order. The universal packing in
Section 4 constrains actual maximum-order failures, but does not
force a cheap cut or settle the comparison. [Physical and counting
checks](local_requests.py).
