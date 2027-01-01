# Boundary exchanges for a concentrated law on maxima

Use one [maximum-order graph](DistanceRecovery.md) at the least
failing cap $C$, first minimizing marks and then bare edges.
Write $n=L(C)>M(C)$ where $M$ denotes triangle-free Ramsey order.
A safe set avoids triangles and bare edges. All unqualified references
to maxima mean originally safe sets of size $C$.

Let $t$ be the smallest possible largest vertex marginal of a
probability law on maxima. We prove
$$
              t\le\frac{2C}{3C+\kappa-o(1)},\qquad
              \kappa=\frac{3+\sqrt5}2>2.61.                     \tag{1}
$$
The denominator correction in [OmissionSchedule](OmissionSchedule.md)
was one. The new mechanism is a two-vertex mark reduction. Two
separate replacement witnesses pay for one triangle transversal,
then two disjoint independent rows can be used in a **single**
replacement. A Ramsey order bound on the interior of the support
forces a second charge. No overlap gap is assumed.

## 1. A price for hiding the large weights

Take any nonnegative vertex weights $w$ of sum one, with support
$U$. Write
$$
 m=\min_F w(F),\qquad m+r=\max_F w(F),\qquad u=\max_x w_x
$$
over maxima $F$. Put $B_j=n-M(C-j)$ for $1\le j\le C$ and set
$$
 b(s)=\max(\{0\}\cup\{1\le j\le C:B_j\le s\}).
$$

Every edge $xy$ has a pair of maxima differing by just $x,y$.
Indeed erase it. For a marked edge this lowers marks and for a
bare edge the final tie-break applies. A resulting excess of size
$C+1$ has all its original conflicts containing both endpoints.
Dropping either endpoint gives the claimed maxima. In particular
$$
                       |w_x-w_y|\le r.                              \tag{2}
$$
This comparison is per edge. There is no simultaneous exchange
assumption.

For $z\ge0$ let $U_z=\{x:w_x>z\}$. For **every** original safe
set $F$,
$$
              |\{x\in F:w_x>z+r\}|\le b(|U_z|).                    \tag{3}
$$
Indeed the points counted have their entire closed neighbourhoods
in $U_z$ by (2). All $j$ of them can return together to any
intrinsic safe set after deleting $U_z$. Hence for $j>0$ the
remainder has rank at most $C-j$, and smaller-cap comparison
requires $|U_z|\ge B_j$. This is a common deletion in the original
graph, including every possible supporting tip.

At $z=0$ at most $b=b(|U|)$ points of a maximum can exceed $r$.
Since $r\le u$, applying this to a heaviest maximum gives
$$
                  m+r\le Cr+b(u-r).                                \tag{4}
$$
More generally one can integrate (3) to replace $b(u-r)$ by
$\int_0^{u-r} b(|U_z|)\,dz$. These bounds require no optimality
of the weights.

## 2. A second bill on the same spread

Take optimal weights and a law in the finite minimax identity
$$
             t=\min_\mu\max_x\Pr_\mu(x\in F)
               =\max_w\min_F w(F).
$$
Thus $m=t$, all points of $U$ have marginal exactly $t$ and
$|U|\le C/t$. Assume $t>1/2$, so $G[U]$ has no original bare
edge by co-occurrence. Put $h=2t-1$ and $\delta=2-3t$.

Recall the two row operations. For any originally safe $D$ attach
a new point to $D$. Old bare edges stay bare and no four-clique
is created. An excess by maximum order supplies a maximum meeting
$D$ in an independent set, of weight at least $w(D)+t-1$ on
that intersection. For any independent $I$ there is a maximum
avoiding it by the same test. One may additionally require that
maximum to miss any specified $x\in U-I$. For marked $x$ replace
it by a point adjacent only to $I$ to lower marks. The forced
excess supplies a maximum missing both. For unmarked $x$ this
last assertion uses $I\subseteq U$, since then $I+x$ is independent.

In particular $u\le\delta$ by [the individual bound](OmissionSchedule.md).
To see it directly, for $x\in U$ take a maximum missing $x$,
apply the first operation to its trace on $U$ to get an independent
set of weight at least $h$, then miss both it and $x$.

Now start instead at a heaviest maximum. Its trace on $U$ gives
an independent set in $U$ of weight at least $h+r$. Choose $A$ of **maximum independent weight** in $U$. The
additional omission applies separately to each point outside $A$,
so
$$
         w_x\le1-t-w(A)\le\delta-r\quad(x\in U-A).
$$
One maximum misses $A$. Thus $t\le C(\delta-r)$.
Combining with (4) yields, for $C>1$,
$$
 t\le(C-1)r+b(\delta-r)
   =(C-1)\delta-(C-1-b)(\delta-r).
$$
For $b\le C-1$ this gives the finite price
$$
 \boxed{\quad 2-3t\ \ge\ \frac{t}{C}
                 \left(1+\frac{C-b}{C-1}\right).\quad}             \tag{5}
$$

For a bound independent of $w$ replace $b$ by $b(2C)$.
Disjoint union gives $B_j>M(j)$, so by
[Ramsey growth](RankLoss.md) this replacement is
$O(\sqrt{C\log C})$. This proves a preliminary version of (1) with constant two and error in the
denominator $O(\sqrt{\log C/C})$. For $t\le1/2$ the asymptotic
bound is automatic.

## 3. Two separate witnesses pay for one common row

Put
$$
        a=w(A)-h,\qquad L=1-t-w(A)=\delta-a,\qquad W=U-A .
$$
Thus $a\ge r$, all weights on $W$ are at most $L$, and
$w(W)=t+L$. Every point of $W$ sees $A$ by maximality and
positive weights. These edges are marked since $U$ has no bare
edge. In particular **every** point of $W$ is eligible for the
single marked replacement.

Suppose $|W|\ge4$. Let $s$ be its fourth largest weight.
Among the four heaviest points take two nonadjacent points,
possible by four-clique exclusion. For each chosen $x$ separately,
§2 gives an original maximum $F_x$ missing $A$ and $x$. Thus
$$
              w\big(W-(F_x\cup\{x\})\big)\le L-w_x\le L-s .
$$
Let $Z$ be the union of these two exceptional sets and put
$z=2(L-s)$. Then $w(Z)\le z$ and **$W-Z$ is originally safe**.
Indeed a triangle there would have to contain both
chosen points, since otherwise it survives in one $F_x$. The
two chosen points are nonadjacent. There are no bare edges to
check. This uses no common choice of the exterior of the $F_x$.

Apply the first row operation to $W-Z$. Its response supplies
an independent $B\subseteq W$ of weight at least
$$
                w(B)\ge h+L-z,\qquad a\ge L-z.                    \tag{6}
$$
The second inequality uses the optimality of $A$. We may maximize
the independent weight of $B$ throughout $W$ afterwards.

In fact for **every nonedge** $xy$ in $W$ the same argument
with $z=2L-w_x-w_y$ shows $w_x+w_y\le a+L=\delta$.
Thus the points of $W$ above $\delta/2$ form a clique of
at most three points. Using the fourth weight in (6) retains
the additional information about the second independent row.

## 4. Paying for two vertices together

Write $D=W-B$. For any two distinct $y,y'\in D$,
$$
              w_y+w_{y'}\le P:=\max(L,z).                          \tag{7}
$$
In fact delete $y,y'$ and add two adjacent sites with respective
rows $A,B$. All new edges are bare by independence and disjointness.
No new four-clique appears. The order is unchanged and marks
strictly decrease. An excess must use exactly one site. Its old
part is an original maximum missing $y,y'$ and one whole row.
Thus $w_y+w_{y'}\le1-t-\min(w(A),w(B))\le P$ by (6).
A violation is a concrete cap-preserving mark reduction.

Here is the resulting finite price. Write $p=t/C$. Then
$$
 t\le Cs+3L.                              \tag{8}
$$
Use a maximum $F$ missing $A$.
All but at most three positive weights it uses are at most $s$.
Since $B$ is independent, $w(B)\le1-t$ by avoidance. Writing $v=w(F\cap B)$, the count gives
$$
 C\ge (v-3L)/s + 2(t-v-L)/P .
$$
Indeed in $D$ at most one weight exceeds $P/2$ and all are at
most $L$. We have $v\le1-t$. When $P\le2s$ the right side
is minimized at $v=1-t$. This yields the second bound
$$
             C\ge \frac{1-t-3L}{s}+\frac{2(h-L)}P
                           \qquad(P\le2s).                         \tag{9}
$$
When $P>2s$ we simply keep (8).

## 5. Combining the prices

It suffices to consider any sequence of growing least-failure
parameters along which $\delta/p$ stays bounded and $t>1/2$.
Equivalently the argument below is a uniform large-$C$ implication
of the displayed order and local inequalities. Then $t\to2/3$,
$u=O(1/C)$ and $|W|\ge4$ eventually since a maximum misses $A$
and has weight at least $t$. Pass to a subsequence with
$$
 a/p\to A_0,\qquad L/p\to L_0,\qquad s/p\to S_0,\qquad
 P/p\to P_0=\max(L_0,2(L_0-S_0)).
$$
From (4), $r\le a$ and $bu=o(1)$ we get $A_0\ge1$.
From (8) and (6),
$$
           L_0\ge S_0\ge1,\qquad A_0\ge2S_0-L_0.
$$
If $P_0\ge2S_0$ then $L_0\ge2S_0\ge2$, giving
$A_0+L_0\ge3$. Otherwise (9) gives
$$
                  1\ge \frac1{2S_0}+\frac1{P_0}.                   \tag{10}
$$
If $P_0=2(L_0-S_0)$ then
$L_0\ge S_0+S_0/(2S_0-1)\ge2$, since the last function
is nondecreasing on $[1,\infty)$. Again the sum is at least $3$.

It remains that $P_0=L_0$. By (10), $L_0>1$ and
$S_0\ge L_0/(2L_0-2)$. Consequently
$$
 A_0+L_0\ge\max\left\{1+L_0,\frac{L_0}{L_0-1}\right\}.
$$
The increasing and decreasing terms meet at
$L_0=(1+\sqrt5)/2$. Their maximum is always at least
$\kappa$. This proves $\delta/p\ge\kappa-o(1)$ and hence (1).

## 6. Scope

The exchange and weighted prices link three different operations
in the same graph. The boundary comparison (3) holds for arbitrary
weights. The common row and two-site comparison require the
positive support of the optimal weights to have no bare edges,
as guaranteed when $t>1/2$. They use actual maxima and the
original marks. The asymptotic conclusion bounds concentration
near two thirds. It does not force $t\le1/2$, provide uniform
marginals $C/n$ or establish the Ramsey comparison.

[Finite checks](boundary_weights.py)
