# Crossing the half bound by two deletions of a weighted prefix

At the least failing cap, let $G$ have safe rank $C$ and order
$n>M(C)$, where $M$ is triangle-free Ramsey order. Put
$$
   r=C-k+1,\qquad b=n-M(C-k)-1,\qquad 1\le k\le C .
$$
Then there is a law on originally safe $r$-sets with every vertex
marginal at most **one half** whenever
$$
                            4b\ge C+2r .                           \tag{1}
$$
In fact the bound is strictly below one half once the integer
threshold in §2 has slack. For $k=o(C)$ the sufficient price is
$(3/4+o(1))C$. The elementary estimate $r/(r+b)$ of
[TrianglePayments](TrianglePayments.md) requires $b\ge r$.
The result includes exact maxima if their price qualifies.
It requires neither maximum order nor a mark tie-break.

There is a local obstruction below the threshold. If the half
bound fails, a **single** set $P$ of $r+b$ points contains more
than $b$ points of every safe $r$-set, and every $r$-subset of
$P$ has frozen safe rank greater than $b$. The latter requirement
persists when the rest of the prefix is deleted, as specified in §1.

## 1. Finite deletion or dispersion

Work more generally with any four-clique-free graph $H$ on $N$
points of safe rank at most $C$. Safety excludes triangles and
bare edges (edges having no common neighbour). Assume $1\le r\le C$
and $0\le b\le N-r$. Suppose every deletion of $b$ vertices
leaves an intrinsically safe $r$-set. These sets stay safe in $H$
when deleted vertices are restored. The same survival holds for
smaller deletions by padding.

Let $t$ be the minimum, over laws on safe $r$-sets in $H$, of
the largest vertex marginal. By finite minimax there are probability
weights $w$ on the vertices such that every safe $r$-set weighs
at least $t$. Let $P$ consist of the $r+b$ heaviest points, with
any fixed tie choice. For every $b$-subset $A$ of $P$,
$$
                          w(P-A)\ge t.                             \tag{2}
$$
Indeed a surviving $r$-set avoids $A$, and the $r$ most expensive
available positions are precisely $P-A$ up to ties.

Suppose $t>1/2$. No safe $r$-set $R$ has $|R\cap P|\le b$.
Otherwise take $A$ containing $R\cap P$, so that
$$
                  2t\le w(R)+w(P-A)\le1.
$$
In particular $b<r$. Given **any** $r$-subset $L$ of $P$, delete
$P-L$. A surviving intrinsic $r$-set must take at least $b+1$
points in $L$, safely in $H-(P-L)$. Thus the following stronger
quantified condition holds
$$
        s_{H-(P-L)}(L)>b\qquad (L\subseteq P,\ |L|=r),              \tag{3}
$$
where the subscript names the host supplying the triangle witnesses.
This implies the frozen rank assertion in $H$. It does **not**
give the same lower bound with witnesses restricted to $H[L]$,
since points outside $P$ remain available as tips.
For example in the complete tripartite graph with three parts
of size two, take $r=4,b=1$. The three full pairs of parts
give $t=2/3$ by symmetry and averaging. Every one-point deletion
survives. Take $L$ to be two parts, and $P$ to include one
further point. Then (3) measures rank four since the remaining
outside point supports every edge on $L$. The induced graph on
$L$ alone has rank two.

In algorithmic form start with **any** probability weights and
a set $L$ violating (3). Try deletion $P-L$. If it survives,
choose a response $R$ and try deletion $A$ as above. The second
response weighs at most $w(P-A)$. Hence one of the two weighs
at most half. The second deletion may depend on the first response.
There is no claim that the two responses are disjoint, that they
are distinct, or that one fixed pair works for all weights.

## 2. Forcing the low-rank set

Define the integer threshold
$$
 b_0=\min\left\{r,\ \max\left\{
      \left\lceil 2r/3\right\rceil,\
      \left\lceil(C+2r-2)/4\right\rceil\right\}\right\}.             \tag{4}
$$
If $b\ge r$ the first part of §1 suffices. Otherwise suppose
$b_0\le b<r$. Greedily pack disjoint original forbidden cliques
in $P$ until none remains. The unused vertices form
a safe set of size at most $C$, so the packing size is at least
$\lceil(r+b-C)/3\rceil$. This is at least $r-b$, since
$4b\ge C+2r-2$. Take $r-b$ packed cliques. Their union fits
inside $r$ points because $3(r-b)\le r$. Fill it arbitrarily
to an $r$-set $L$ in $P$. The cliques remain forbidden in
$H-(P-L)$. Thus at most $r-(r-b)=b$ vertices of $L$ can be
selected, contradicting (3). This proves $t\le1/2$.
In (1), $C\ge r$ ensures $b\ge2r/3$.

The exact obstruction can be stronger than the packing test.
Every candidate $L$ must have cover number below $r-b$ on its
internal forbidden cliques, **including** edges whose entire
tip set is in $P-L$. In particular the proof works for any
disjoint collection of regions of total order at most $r$ with
sum of frozen cover numbers at least $r-b$. It also works if
the only way to reach this bill uses the extra bare edges of
the one chosen deletion. A maximal packing is just a way to
guarantee a suitable $L$ without further structural information.

## 3. A strict margin and the actual Ramsey comparison

For all $b\ge b_0$ the following bound holds
$$
                  \boxed{\quad t\le\frac{r}{2r+b-b_0}.\quad}        \tag{5}
$$
Indeed take optimal weights with support of order $u$. Every
positive coordinate has marginal $t$ under an optimal law, by
equality in the expected payoff. Thus $ut\le r$. First delete
the $b-b_0$ heaviest points $Z$. The support has more than $b$
points by survival. In $H-Z$ every $b_0$-deletion still survives,
and its rank is at most $C$. The half result in that graph gives
an intrinsically safe $r$-set of weight at most $(1-w(Z))/2$
by averaging. This is originally safe. Hence
$$
         2t\le1-w(Z)\le 1-(b-b_0)/u\le1-(b-b_0)t/r.
$$
The same proof permits $b_0$ computed using a verified smaller
rank bound after the common preliminary deletion if that bound
is known in advance.

For $H=G$ at the least failure the stated $b$ works because
$n-b=M(C-k)+1$ forces intrinsic rank at least $C-k+1$ by
smaller-cap comparison (including $M(0)=0$). The same holds
after any prescribed preliminary deletion of $z\le b$ points
with budget $b-z$. These arguments use no assumption on the
differences of consecutive Ramsey numbers. If one of the two
deletions in §1 fails to survive, it directly gives the excluded
smaller-cap graph. When fewer than $M(k)$ vertices are removed
one may also insert a disjoint triangle-free extremizer at cap
$k$ for strict order gain.

For instance if $k=o(C)$ and $b/C\to\lambda>3/4$ finite, (5)
gives $t\le1/(5/4+\lambda)+o(1)$. The price in this application
is the actual $n-M(C-k)-1$, so it can reach this range before
the disjoint-union lower bound $M(k)$ does.

## 4. Scope and checks

The half bound concerns a probability distribution. It does not
provide two disjoint maxima. At a smaller price (3) can survive
the elementary packing argument, and even (5) does not give the
uniform marginals $r/n$ in general. No contradiction at all
caps follows.

[Finite checks](prefix_half.py) test the two dependent deletions,
the host used in (3), the integer rounding and the marginal LP
on small graphs. No Lean claim is made.
