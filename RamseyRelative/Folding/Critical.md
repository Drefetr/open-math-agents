# Degree two on a pentagon and the sharp Ramsey gap

Write $M(b)=M_3(b)$ and $b=C-1$. A **blocked** side admits no single
new vertex with all old edges fixed, as in [Blocker](../Traces/Blocker.md).
A **repair** here can change old edges or even use an entirely different
triangle-free graph of order $|H|+1$ and cap $C$. We distinguish failure
of specific constructions from failure of all repairs.

There are two useful conclusions.

* In a one-step obstruction with adjacent degree-two vertices, their
  other neighbours must have **identical external neighbourhoods**.
  Failure of the explicit four-vertex construction below already
  forces this after taking the appropriate three-vertex deletion.
* Eliminating this final form for *abstract* connected, edge-critical,
  blocked sides at cap $b+1$ is equivalent to $M(b+1)\ge M(b)+4$.
  The argument does not realise these abstract sides as terminal
  pairs of a capped noncolourable host.

## 1. The two independent parts of a transversal

Let $H$ be triangle-free with $\alpha(H)=b+1$. A degree-two vertex
$v$ has neighbours $x,y$. Put
$$
 T=H-\{v,x,y\},\qquad A=N_H(x)\setminus\{v\},\quad
 B=N_H(y)\setminus\{v\}.
$$
Here $A,B$ are independent subsets of $T$. We have $\alpha(T)\le b$
by adjoining $v$. If the inequality is strict, add two disjoint
edges to $T$ to obtain order $|H|+1$ at cap $b+1$.
Henceforth $\alpha(T)=b$. Then $Q=A\cup B$ meets every independent
$b$-set of $T$, since otherwise one could append $x,y$ to that set.
Call such a set $Q$ a transversal. Conversely this condition suffices
for the cap of $H$, since both endpoints are needed to gain two
vertices on the path $x,v,y$.

If every edge of $H$ is critical for independence, $A,B$ are disjoint
and $Q$ is an inclusion-minimal transversal. Indeed erasing $xa$ for
$a\in A$ gives an independent $(b+2)$-set containing $x,a$. It omits
$v$ and must include $y$ by the cap on $T$. Its part in $T$ is
therefore an independent $b$-set meeting $Q$ only in $a$, and
$a\notin B$. The same holds on exchanging $A,B$. These are the
private maximum sets of the transversal. Criticality of $vx,vy$ also
implies both parts are nonempty, since one needs maximum sets in
$T$ avoiding $A$ and avoiding $B$, respectively.

Conversely, suppose $T$ itself has every edge critical. Any minimal
transversal partitioned into two nonempty independent parts $A,B$
gives an edge-critical $H$ of independence $b+1$ by this construction.
A critical witness in $T$ gains $v$. Private maxima gain $x,y$ when
the corresponding incident edge is erased. After erasing $vx$, a
private maximum for any member of $B$ gains $v,x$, and symmetrically
for $vy$.

## 2. A four-cycle repair and rigidity under changing one vertex

Two **disjoint bipartite transversals** in $T$ suffice to repair $H$.
Take a new four-cycle and join its two opposite vertices to the
respective parts of the first transversal. Do the same for the other
opposite pair and the second transversal. Each new neighbourhood in
$T$ is independent and consecutive ones are disjoint. Thus the graph
is triangle-free. An independent set taking two new vertices takes
an opposite pair and must miss a whole transversal in $T$. Its old
part has size at most $b-1$. The other cases cost at most $b+1$ as
well. The order is $|T|+4=|H|+1$.

For example two vertices at distance at least three (including infinite
distance) have disjoint closed neighbourhoods. Each is bipartite and
hits all maxima by maximality. Also, deleting a noncritical edge leaves
its ends at distance at least three, since $T$ was triangle-free. This
recovers the non-bicritical criterion at an extremal order in
[Corollary 6 of *A small step forwards on the Erdős–Sós problem
concerning the Ramsey numbers R(3,k)*](https://www.sciencedirect.com/science/article/pii/S0166218X16302682).
Failure of these repairs requires that $T$ be both edge-critical
and maximal triangle-free.

**Stronger restriction.** For every $z\in T$, fixing $T-z$ determines
the whole neighbourhood of $z$ uniquely among triangle-free completions
of cap $b$, or we have a repair.

To prove this, put $U=T-z$, $B_0=N_T(z)$ and let $A_0$ be another
possible neighbourhood on $U$. Both are independent and meet every
independent $b$-set of $U$. If $A_0$ is a proper subset of $B_0$,
one may erase a noncritical edge and apply the preceding construction.
Otherwise take $a\in A_0\setminus B_0$. Use the two transversals
$$
 N_T[a],\qquad
 Q'=\{z\}\cup(A_0\setminus\{a\})\cup(B_0\setminus N_T(a)).
$$
They are disjoint by independence of $A_0$ and $a\notin B_0$. For
$Q'$ use the independent parts
$\{z\}\cup(A_0\setminus(B_0\cup\{a\}))$ and
$B_0\setminus N_T(a)$. An independent $b$-set missing $z$ must meet
both $A_0,B_0$. It either meets $A_0$ away from $a$, or it contains
$a$ and can only meet $B_0$ outside $N_T(a)$. This proves the
transversal claim and gives the required four-cycle repair.

## 3. Adjacent degree-two vertices

Let $x,p,q,y$ be the consecutive vertices, with $p,q$ of degree two.
The only difficult case has a pentagon through them, so $xy$ is
absent. Indeed if $xy$ is present, triangle-freeness prevents $x,y$
from having a common neighbour and the pair can be suppressed.
Put $U=H-\{x,p,q,y\}$. The two three-vertex deletions are
$T_y=U+y$ and $T_x=U+x$, both of cap $b$. If either has lower
independence, the disjoint-edge repair applies. Otherwise uniqueness
from §2 forces
$$
             N_H(x)\setminus\{p\}=N_H(y)\setminus\{q\}.       \tag{1}
$$
In other words $H$ arises from $T_y$ by replacing $y$ by a four-vertex
path with both ends inheriting the old neighbourhood. Every common
external neighbour yields exactly one pentagon through the pair, and
these are all such pentagons.

If $b\ge3$, any vertex of degree at most two in $T_y$ gives a second
cheap neighbourhood removal. The two-removal argument of
[Credit](Credit.md) recovers the debt. Hence the remaining adjacent
pair lies on at least **three** pentagons. For a degree-two vertex with
no degree-two neighbour, the private maximum condition of §1 still
applies, but (1) is not asserted.

## 4. Why the adjacent case reaches a Ramsey difference

For each $b\ge2$ the following statements are equivalent.

1. $M(b+1)\ge M(b)+4$.
2. Every triangle-free graph at cap $b+1$ containing a degree-two
   vertex admits a repair.
3. Every connected edge-critical, blocked triangle-free graph of
   independence $b+1$ containing an adjacent degree-two pair satisfying
   (1) admits a repair.

For $1\Rightarrow2$ delete the closed neighbourhood to see
$|H|\le M(b)+3$, then restrict an extremal cap-$(b+1)$ graph.
The implication $2\Rightarrow3$ is immediate.

For $3\Rightarrow1$ take an edge-minimal triangle-free graph $T$
of order $M(b)$ subject to independence at most $b$. Its independence
is exactly $b$ since otherwise an isolate could be added. It is
blocked by extremality and all its edges are critical. It is connected,
since two nonempty parts with no crossing edges could be merged by
[the matching construction](../Traces/Live.md), gaining at least
one vertex at unchanged cap. Pick a vertex $r$ and expand it into
$x,p,q,y$ as in (1). Equivalently in §1 take $v=p$, endpoints $x,q$,
base $T$ with $r$ renamed $y$, and parts $N_T(r),\{r\}$. This is
a minimal transversal. The closed neighbourhood hits all maxima,
a maximum containing $r$ witnesses $r$, and for each neighbour $u$
a critical witness after erasing $ru$ with $r$ removed witnesses $u$.
A maximum containing $r$ exists by retaining $r$ instead of $u$ in
any such witness. The expansion is connected and edge-critical by §1.

It is also blocked. Given an independent set $I$ of the expansion,
keep its part $I_0$ outside the path and add $r$ to $I_0$ in $T$
if $I$ uses an endpoint. This is independent. Take a disjoint
maximum of $T$ using blockage. If it contains $r$, replace $r$ by
$x,y$, which $I$ avoids. Otherwise add one of $p,q$ absent from $I$.
Both choices give a disjoint independent $(b+1)$-set in the expansion.
Thus statement 3 applies, and the repair has order $M(b)+4$.

For example, at $b=2$ expanding a vertex of a five-cycle gives a
genuine obstruction at order eight and cap three. Indeed any
triangle-free graph at cap two has order at most five. Its neighbourhoods
have size at most two and at order six a vertex would have at least
three non-neighbours besides itself, including an independent pair.
At cap three and order nine a triangle-free graph must have every
degree at most three, and each vertex has at most five non-neighbours
besides itself by the preceding bound. This would require a cubic
graph of odd order.

This equivalence is about unrestricted existence on abstract inputs.
It places no condition on the second side, the original safety cap,
or the paid route. In particular one cannot infer a counterexample
to the host comparison from a tight ordinary Ramsey difference.

## Controls

Run `python3 -B RamseyRelative/Folding/critical.py` from the repository
root. All 6,227 labelled triangle-free bases on two through six vertices
are considered. The script checks 349,340 alternative neighbourhoods
with a new endpoint, including direct independence tests on 12,164
four-cycle outputs through base order five. It also checks 832
four-vertex path expansions of critical bases at nonisolated roots and
65,411 choices of two independent parts hitting all maxima of a
critical base. These finite controls use no numerical Ramsey inputs.
