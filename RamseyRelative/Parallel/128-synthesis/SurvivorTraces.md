# One omission law from surviving traces

Fix the least failing cap $C$ and a four-clique-free graph $G$ of maximum
order $n=L(C)>M(C)$ at safe cap $C$, with fewest marked edges there.
Safety excludes triangles and edges on no triangle. Write $M(j)$ for the
maximum triangle-free order at independence number at most $j$.
Use the notation of [MixedOmissions](MixedOmissions.md)
$$
  1\le k\le C,\quad |Z|<k,\quad H=G-Z,\quad s=k-|Z|,\quad
  r=C-k+1,\quad b=n-M(C-k)-1-|Z|.
$$
A response is an intrinsically safe $r$-set of $H$. After **any**
further deletion $D$ of at most $b$ vertices there is a response
intrinsically safe in $H-D$, by smaller-cap comparison. Restoring
vertices preserves its safety. Disjoint union gives
$b\ge M(k)-|Z|\ge k+1$.

Take any region $U$, including a union of proposed repair regions.
Write $t$ for the least possible largest inclusion probability on $U$
under one law on responses. Take $t=0$ for an empty region.

## A surviving trace suffices

**If even one response $F$ has vertex cover number at most $s-1$
on $H[F\cap U]$, then $t<1/2$.** The response can be chosen after
deleting $b$ points anywhere, including tips outside $U$. Only the
edges actually coexisting in that response need covering.

More generally, draw any random pair $(F,A)$ with $F$ a response,
$A\subseteq F\cap U$ and $\operatorname{vc}(H[A])\le d\le s-1$.
Put $a=s-d$ and
$$
       \beta=\max_{v\in U}\Pr(v\in F-A).
$$
Then
$$
        2r\beta<a \quad\Longrightarrow\quad t<1/2.              \tag{1}
$$
Thus different first responses can leave different vertices unpaid.
On a region containing no edge bare in $H$ the bound is directly
$t\le r(1+\beta)/(2r+a)$.

**Proof.** Work first on such a region. For each outcome choose a
cover $X$ of $H[A]$ of size at most $d$. We can miss all of $A$
and any $a$ specified vertices of $U-A$ in one second response.
Start afresh at $H$, with independent row $A-X$. Of $X$ and the
extra exclusions put those incident to no mark of $G$ into the row.
They are isolated on $U$. Physically delete the others, at most $s$,
and insert $k$ independent sites adjacent precisely to the enlarged
row. All new edges are bare. Order increases or ties with strict
mark decrease since a tie deletes $s>0$ marked vertices beyond $Z$.
A forced safe excess has at least $r$ old points and uses a site,
hence misses the row. Take $r$ old points and restore the deletions.

Conditionally on $(F,A)$, responses avoiding $A$ therefore admit
a law with all marginals on $U-A$ at most $r/(r+a)$. For any
probability weights there, exclude the heaviest $a$ points or all
if fewer. The next $r$ weights sum to at most $r/(r+a)$ by averaging
and padding with zeros. Apply finite minimax. Mix the first response
with probability $\lambda=r/(2r+a)$ and the conditional second
response otherwise. Each marginal is at most
$$
    \lambda\big(\Pr(v\in F)+\Pr(v\notin A)\big)
       \le\lambda(1+\beta).
$$

For arbitrary $U$, suppose $t\ge1/2$. By minimax choose probability
weights $w$ on $U$ maximizing the minimum response weight $t$, with
smallest support $U_0$. No edge bare in $H$ lies in $U_0$. Subtract
the smaller endpoint weight at both ends of such an edge. Each
response loses at most that weight, and renormalization gives minimum
at least $t$ on smaller support. Total mass cannot vanish since both
endpoints can be deleted together. Restrict $A$ to $U_0$ and use
the previous mixture there. Its expected $w$-weight is below $t$
under (1), a contradiction. This proves the assertion without
requiring agreement between separately optimized laws.

## The weight that must survive every deletion

Let $t\ge1/2$ and use the same $w,U_0$. For **every** response $F$,
put $R=F\cap U_0$. For any $X\subseteq R$ of size $d\le s$ and
independent $I\subseteq R-X$, take $A=X\cup I$. The conditional
second law above, also valid for $a=0$, gives
$$
 t\le \frac{r}{r+s-d}(1-w(A)),\qquad
 w(R-X-I)\ge w(R)+t-1+\frac{(s-d)t}{r}.                         \tag{2}
$$
The right side is at least $2t-1+(s-d)t/r$. Thus after $d$ free
points every weighted vertex cover of $H[R-X]$ still costs at least
this much. In particular $H[R]$ has cover number at least $s$,
or at least $s+1$ if $t>1/2$.

This gives an explicit way to price a weighted independence guarantee.
In $J=H[R-X]$ let $p_v$ be any guaranteed simultaneous lower
marginals for an independent set. Equivalently assume every
nonnegative priority vector $z$ permits an independent set worth
at least $\sum z_v p_v$. Then
$$
 \sum_{v\in J} w_v(1-p_v)\ \ge\
        w(R)+t-1+(s-d)t/r.                                      \tag{3}
$$
Use $z=w$ in (2). One can set $p_v=1/(1+\deg_J v)$ by taking local
minima of a random ordering, or substitute the proposed
$c\log(\deg_J v+2)/(4(1+\deg_J v))$ wherever that weighted
hypothesis is available. No external estimate is needed here.
Isolates can always have $p_v=1$. Compatibility in this use follows
from a **single** independent row. There is no summation of gains
from separate rewiring operations.

### A physical test before finding the response

Take $|D|\le b$, $X\subseteq U_0-D$ with $|X|\le d\le s$, and
$Y\subseteq U_0-(D\cup X)$. If no triangle in $H-D$ has two
vertices in $U_0-(D\cup X\cup Y)$, then
$$
             w(Y)\ge 2t-1+(s-d)t/r.                             \tag{4}
$$
Choose $F$ intrinsically safe in $H-D$. Every edge of $R$ has
a tip in $H-D$ outside $F$. Thus $R-(X\cup Y)$ is independent.
Apply (2) with $X\cap R$. The same test with $U$ replacing $U_0$
works by restriction. In particular a deletion of cost $b$ followed
by $s-1$ endpoint exclusions clearing these triangles forces
$t<1/2$. Randomized choices with maximum probability of belonging
to $Y$ below $(s-d)/(2r)$ suffice too.

Conversely at half the triangles meeting $U_0$ at least twice
have transversal number at least $b+1$. Any maximal vertex-disjoint
packing has at least $\lceil(b+1)/3\rceil$ triangles. Moreover
after each such deletion $D$ **one and the same** surviving trace
contains at least $\lceil s/2\rceil$ disjoint edges by maximal
matching, all supported outside the trace in $H-D$. These latter
tips may coincide. The transversal price uses the full Ramsey
budget, whereas [the earlier internal triangle test](MixedOmissions.md)
costs $2s-1$ and counts only internal triangles. The families differ.

## A boundary check and the remaining gap

On $q=B+s-1$ disjoint triangles with $s\ge2$, take the entire
vertex set as region and $B\ge 2s$. The internal triangle cover
cost is $q$. Even $B$ physical deletions leave $s-1$ intact
triangles, and making every such triangle have at most one
unexcluded vertex takes at least $2(s-1)$ further exclusions.
Yet deleting one tip in each of $B$ blocks leaves every intrinsic
safe trace coverable by $s-1$ vertices. This separates the adaptive
test from the static sufficient tests. This control fails order
extremality. In fact with $C=2q$, $k=s$, $Z$ empty and
$B=M(k)-1$ (when $B\ge2s$), the deletion already drops rank by
$B$ and disjoint union buys a strict order gain. It cannot model
the survival hypothesis.

We have no proof that a cheap trace or a mixture satisfying (1)
must occur. In particular high transversal cost alone does not
supply the required weighted surviving traces, and obtaining a
law below half alone does not finish the Ramsey comparison.

[Checks](survivor_traces.py) exercise the conditional mixture,
the weighted test and the distinction between intrinsic and frozen
support.
