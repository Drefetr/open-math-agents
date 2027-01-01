# Extra triangle constraints from a nearly full remainder

Suppose the half-marginal conclusion fails in
[PrefixHalf](PrefixHalf.md). The dual weights there pick one
region on which *all* sufficiently large subsets must have high
safe rank. The primal law in the same minimax problem now forces
extra triangles in that region. We can use them simultaneously
with a disjoint packing even when they reuse points of its
remainder.

Here is a general form of the result. Let $H$ be four-clique-free
of safe rank at most $C$, with $1\le r\le C$. Safety excludes
triangles and bare edges. Suppose every deletion of $b$ points
leaves an intrinsically safe $r$-set, where $0\le b\le |H|-r$.
Let $t$ be the minimum possible largest vertex marginal of a law
on safe $r$-sets in $H$. Then
$$
 \boxed{\quad 3b\ge2r,\qquad 63b\ge15C+32r-44,\qquad
              27b\ge7C+13r-19
              \quad\Longrightarrow\quad t\le1/2 .\quad}             \tag{1}
$$
One can always use the earlier threshold instead when smaller.
For $r=C-o(C)$ the sufficient leading coefficient is now $47/63$
in place of $3/4$. The more general local test in §3 allows any
witness multiplicity and any subfamily size. It identifies what
must fail even when (1) does not apply.

## 1. One support with both properties

Assume $t>1/2$. Take an optimal probability law and optimal
probability weights $w$ by finite minimax. Every safe $r$-set
weighs at least $t$. Every point of the positive support $U$
has marginal exactly $t$, by equality of the expected payoff.
Thus any two points of $U$ co-occur, and no edge there is bare
in $H$. An edge may have its only tips outside $U$.

Let $P$ be the heaviest $r+b$ vertices, **discarding zero weights**.
Write $|P|=p+b$, so $p\le r$. Survival gives $|U|>b$.
For every $b$-subset $A$ of $P$, a surviving $r$-set has
weight at most $w(P-A)$, since these are the heaviest remaining
positions up to zeros. Thus $w(P-A)\ge t$. Every safe $r$-set
must meet $P$ in more than $b$ points. Otherwise extend its
intersection to such an $A$ and the two disjoint weight bills
sum to more than one.

For **every** $p$-set $L\subseteq P$, deletion of $P-L$ now
forces a safe $r$-set taking at least $b+1$ points of $L$.
In particular, writing $\tau(L)$ for the minimum number of
points hitting all triangles in $L$,
$$
                         \tau(L)<p-b.                              \tag{2}
$$
Here $p>b$. At the same time every $V\subseteq P$ contains
a safe set of size at least $t|V|$, by taking an intersection
with a draw from the optimal law. This last property need not
hold on a prefix padded with zero-weight vertices.

## 2. A general crossing lemma

Let $W$ be any safe set of size $C-g$ and $X$ disjoint from $W$,
with $W\cup X\subseteq U$. Fix an integer $h\ge2$. Greedily take
crossing triangles in $W\cup X$ with no repeated point in $X$
and with each point of $W$ used at most $h$ times. For any
maximal such collection of $j$ triangles,
$$
                   |X|\le (2+2/h)j+2g .                            \tag{3}
$$

Indeed let $a$ count used points of $X$, and $D$ the points
of $W$ used exactly $h$ times. There are $3j-a$ incidences in
$W$, hence $|D|\le(3j-a)/h$. Write $V$ for the unused part of
$X$. No triangle crosses $V,W-D$, by maximality. Take a safe
subset of $V$ of size at least $t|V|$ using §1. Its union with
$W-D$ is safe in $H$, since no original bare edge lies inside
the support. Consequently
$$
 t(|X|-a)\le g+|D|,\qquad
 |X|\le 2g+6j/h+(1-2/h)a .
$$
Use $a\le2j$. This proof charges only the points actually
saturated by the construction. It never requires any unchosen
point of $W$ to participate in a new triangle.

## 3. Keeping the original packing and the crossing triangles

Take **any maximal** vertex-disjoint triangle packing in $P$,
of size $m$. Its unused set $W$ is safe, so
$$
 g=C-p-b+3m\ge0 .
$$
If $m\ge p-b$ and $3(p-b)\le p$, already (2) fails by putting
$p-b$ triangles inside $L$. Otherwise consider the case
$d=p-b-m\ge1$. The following simultaneous inequalities are
impossible for any integers $h\ge2$ and $1\le s\le m$:
$$
 \begin{split}
 3s&>(2+2/h)(s+h(d-1))+2g,\\
 3m+2(s+h(d-1)+1)&\le p .                                         \tag{4}
 \end{split}
$$

Choose any $s$ packed triangles and let $X$ be their $3s$
vertices. By (3) we can take
$j_0=s+h(d-1)+1$ crossing triangles. Put **all** original packed
vertices and the $W$-points of these $j_0$ triangles inside one
$p$-set $L$, possible by (4). Suppose a cover of the triangles
in $L$ has size at most $m+d-1$. It must spend at least $m$
points on the original packing. Let it use $s+u$ points on $X$
and $v$ on $W$. The other packed triangles cost at least $m-s$,
so $u+v\le d-1$. It can cover at most
$$
                 s+u+hv\le s+h(d-1)<j_0
$$
of the chosen crossings. This contradicts (2). The original
packing and crossings are not being added as disjoint packings.
Only the spare omissions can be used on the shared witnesses.
In particular the same argument works if the crossing construction
stops as soon as this many triangles have been found.

The proof also gives a deletion certificate in the selected
prefix. If the deletion $P-L$ succeeds in leaving an $r$-set,
its intersection with $P$ has at most $b$ points by this cover
bound. Deleting a $b$-set $A$ covering that intersection then
cannot leave an $r$-set of the stipulated minimum weight. Both
deletions use the original graph as their starting point.

## 4. Eliminating the parameters

Under (1) we may assume $b<r$, otherwise §1 is impossible.
As $3b\ge 2r\ge2p$, we have $3(p-b)\le p$, so the direct
packing case of §3 applies whenever $m\ge p-b$. Thus $d\ge1$.

Take $h=4$ when $d\ge1$. Set
$$
 A=C+2p-4b,\quad g=A-3d,\quad
 s=4g+20(d-1)+1.
$$
Thus $d\le A/3$. The first line of (4) holds strictly.
For $s\le m$ it suffices that
$$
 p-b\ge 4A+9d-19,
$$
which follows from $p-b\ge7A-19$ by the last price in (1)
and $p\le r$. For the space in the second line of (4) we need
$$
 3b-2p+3d=p-3m\ge 8g+48d-44.
$$
Equivalently $3b-2p\ge8A+21d-44$, which follows from
$3b-2p\ge15A-44$ by the middle price in (1). This proves
the contradiction in this case.

## 5. Ramsey order and scope

In the least failure of the comparison take $H=G$ of safe rank
$C$ and order $n>M(C)$, where $M$ is triangle-free Ramsey order.
At $r=C-k+1$, put $b=n-M(C-k)-1$. Intrinsic survival follows by
smaller-cap comparison. This uses no hypothesis on individual
Ramsey jumps and no tie-breaks. A failure of survival gives an
actual smaller-cap contradiction.

Let $b_*$ be the least nonnegative integer satisfying (1), or the
threshold in [PrefixHalf §2](PrefixHalf.md) if smaller. For $b\ge b_*$
the same preliminary deletion as in that note gives
$$
                         t\le r/(2r+b-b_*).
$$
Indeed the support has size at most $r/t$. Delete its heaviest
$b-b_*$ points, of weight at least $(b-b_*)t/r$. The remainder
has the half bound at budget $b_*$ and rank at most $C$, so an
$r$-set of at most half the remaining weight exists. It is safe
in the original graph.

The unresolved case of (4) includes a large deficit $g$ in the
unused set and insufficient room to retain the actual witnesses.
The crossing lemma does not provide a proof at all deletion
budgets or a general Ramsey comparison.

[Finite checks](crossing_witnesses.py) exercise witness reuse,
the support-law premise, the cover count and integer elimination.
