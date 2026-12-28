# Competing transversals at an actual degree-three root

Work in a K₄-free host $G$ of safe cap $C=b+1$, with $C\ge4$.
Let $F$ have $N$ vertices and a good signing of its ambient marked
edges. Write $H,K$ for its two triangle-free sides. Both include
every ambient bare edge in $F$, and all host triangles in $F$ use
both colours. We may interchange $H,K$. In this note red means
the marked colour of $H$. A repair means a triangle-free graph
of order $N+1$ at cap $C$, allowing changes to old edges.

## 1. The residual problem

For $N_H(v)=\{x,y,z\}$ put $T=F\setminus N_H[v]$. We also use $T$
for the induced graph $H[T]$ when the meaning is clear.
Each independent set of $T$ extends by $v$ in $H$, hence safely in
$G$. Thus $\alpha(T)\le b$. If strict, take the disjoint union of
$T$ with a pentagon. This already repairs the deletion.

A candidate is an independent subset of $T$ meeting every independent
$b$-set of $T$. It gives a triangle-free completion of order $N-3$
at cap $b$ by inserting a vertex with that neighbourhood. If two
candidates differ we get a repair by [the unique-neighbourhood
argument](../Folding/Critical.md#2-a-four-cycle-repair-and-rigidity-under-changing-one-vertex).
Explicitly for $a\in A\setminus B$ use five vertices $p,q,r,s,t$
with edges $pr,ps,qr,qs,rt$ and respective neighbourhoods
$$
 \{a\},\quad N_T(a),\quad A\setminus(B\cup\{a\}),\quad
 B\setminus N_T(a),\quad B .
$$
These neighbourhoods are independent and disjoint on the new edges.
Every available pair of new vertices excludes an entire transversal
from the old part. For $p,q$ use maximality of every maximum, for
$r,s$ use $A$ away from $a$, or $B$ outside $N_T(a)$ when $a$ is
chosen. The remaining pairs use $t$. For the only independent triple
$p,q,t$, the old part can gain $a$ while still avoiding $B$, so has
size at most $b-2$. This gives the cap and order directly.

In a failure the unique candidate, if present, is maximal independent
and inclusion-minimal as a transversal. Any larger independent set or
smaller transversal would give a second completion. In particular each
member has a private maximum. These conclusions concern an unrestricted
one-step failure, stronger than inability to append a single star to $H$.

## 2. Two families and a precise test for a marked spoke

Write $A_w=N_H(w)\cap T$. For two distinct neighbours $x,y$ of $v$
in $H$, $A_x\cup A_y$ hits all independent $b$-sets. An avoiding
set could gain $x,y$ in $H$ since $H$ is triangle-free. In fact at
most one of the three unions can be independent in a failure, even
counting repetitions. See [Structural](Structural.md).

For an ambient marked spoke $vw$ in $H$ define
$$
 Y_w=N_G(w)\cap T,\qquad D_w=Y_w\cap N_G(v),\qquad
 Q_w=A_w\cup D_w .
$$
Here $D_w$ can overlap $A_w$. Its members see $v$ in blue. They
can see $w$ in either colour. The common-neighbour set $D_w$ is
independent in $G$ by K₄-freeness. Thus $Q_w$ fails independence
precisely when a red edge joins $D_w\setminus A_w$ to
$A_w\setminus D_w$. The latter endpoint cannot see $v$ even in
$G$, or it would complete a K₄. The two other edges from these
endpoints to $w$ are respectively blue and red.

**Star test.** Choose $X\subseteq Y_w$. Impose the following rules.

1. Include all of $D_w$ and all ambient bare neighbours of $w$ in $T$.
2. Meet every blue edge of $G[Y_w]$.
3. Contain no red edge of $G[Y_w]$.

The first two rules are equivalent to the assertion that **every**
$H[T]$-independent set $I$ avoiding $X$ extends safely by $v,w$.
Indeed $I+v$ is safe. The edge $vw$ is marked, rule 1 excludes bare
edges from $w$ and triangles through $vw$, and a triangle from $w$
to two members of $I$ would use a blue edge missed by rule 2.
Conversely, singletons test rule 1 and pairs test rule 2.
Every edge in the link is marked through $w$. Thus rule 3 is exactly
independence of $X$. The safe cap gives the hitting conclusion
from rules 1 and 2, so all three rules give a candidate.

$Q_w$ satisfies rules 1 and 2. In particular a blue edge of $Y_w$
with neither endpoint in $A_w$ would make an all-blue triangle.
This proves the proposed hitting lemma, including when the marking
witness for $vw$ is outside $F$. The test permits dropping redundant
vertices of $A_w$ and changing the cover. A search over $X$ need
not keep any originally red neighbour except those required by the rules.
No safety claim about arbitrary rewiring is used.

**Exact obstruction for this test.** Before forcing $D_w$, the
old choice $A_w$ satisfies the other constraints. A bare pin has
no incident link edge. Regard membership as a positive literal.
A red edge sends a positive literal to the negative literal at
its other end, and a blue edge sends a negative to a positive.
Forcing all of $D_w$ succeeds exactly when there is no odd walk
between members of $D_w$, possibly the same member, whose edge
colours alternate starting and ending red.

Indeed such a walk propagates a contradiction. Conversely close
the positive pins under these implications. A conflict at any
variable gives a path from a pin to a negated pin by reversing
and negating one of the two paths. In the absence of conflict,
use the forced values and keep the old assignment elsewhere.
A newly broken clause would have forced its other literal, which
is impossible. This also gives a direct polynomial test for a second
solution by forcing one value to differ and testing again, including
the extra literal in the initial queue and checking both polarities.
The walk criterion with two positive endpoints refers to the original
pins alone.

## 3. Coincidences still pay

Let $w,w'$ be distinct marked side neighbours of $v$ nonadjacent
in $G$. If **each** spoke has a solution to the star test, there
is a repair. Only equality of the solutions $X$ needs proof. In this
case every independent $I$ of $T$ missing $X$ extends safely by
$v,w,w'$ together. The individual extensions are safe and a forbidden
edge or triangle involving both $w,w'$ would need $ww'$. Hence
$$
                         \alpha(T-X)\le b-2 .
$$
At $\alpha(T)=b$, $X$ is nonempty and deleting any one member
still leaves a transversal. This supplies two distinct candidates.
The proof even works for a common independent set in $T$ satisfying
the two systems of covering rules without a restriction to either link.

Consequently in a failure the marked spokes admitting a solution
have endpoints forming a clique in the triangle-free link, so there
are at most two. If two work, their endpoints must be adjacent.
As the common solution is contained in both links, every member
of either $D$ would make a K₄ with $v,w,w'$. Both $D$ sets are
therefore empty. Now $A_w,A_{w'}$ themselves work, forcing
$A_w=A_{w'}$. In particular deleting $vw$ preserves the cap, since
every newly independent set uses $v,w$ and misses $A_w$ in $T$.
The same holds for $vw'$ separately. If all incident edges are
independence-critical, at most **one** marked spoke can work.
Criticality of the actual signing has to be checked, not assumed
after independently trimming two sides.

More generally, for any set $J$ of mutually host-nonadjacent
marked neighbours of $v$ in $H$ and covering sets $X_w$ as above,
$$
                \alpha\left(T-\bigcup_{w\in J} X_w\right)
                      \le b-|J|.
$$
Use the same safe extension by $v$ and all of $J$. This gives a
joint inequality on lower traces even when the $X_w$ contain edges.

## 4. Returning a completion to the host

A star solution at $w$ gives a graph on $T+w$. Its independent
sets extend safely by $v$. It retains all bare edges and splits
every old triangle, by rules 2 and 3. All link edges at $v$ inside
$T+w$ are retained, by rule 1 and the absence of blue edges among
blue neighbours of $v$. Thus one may vary this signing as long as
these link edges stay red. For a vertex $a$ of $T+w$ incident
to none of the pinned link edges, the colours of the marked spokes
at $a$ must have a **unique** feasible choice in a failure. Any
second choice gives two completions of order $N-3$ differing only
at $a$, so the four-cycle repair applies. By the small-link argument
in [Rigidity](Rigidity.md), every nonempty component of the link
on its ambient marked neighbours inside $T+w$ has order at least
seven. This includes isolated marked neighbours as violations.
The test can detect a repair far from $v$ with just one original
candidate.

If $w$ has no host neighbour among the other two members of
$N_H(v)$, a star solution also lifts to a good signing of **all**
of $F$ reducing the red degree of $v$ to two. Change $vw$ to
blue, use red exactly on the marked contacts of $w$ in $X$, and
keep every other sign. Triangles at $w$ inside $T+w$ split, and
each triangle through $vw$ has its third vertex in $D_w$ and
its edge to $w$ red. No triangle at $w$ remains to check.
This reduction enters the degree-two case. It is not by itself
a repair.

## 5. The ordinary Ramsey boundary

Write $M=M_3$. In a one-step failure $N=M(C)$. The original
residual order gives $M(C)-M(b)\le4$. The edge merge gives a
lower bound of three. Existence of even **one** candidate forces
the difference to be three. A difference of four would mean that
$T$ itself has extremal order at cap $b$ and no candidate can
exist. The converse implication from a difference of three to
existence of a candidate on this particular $T$ has not been
shown. Two candidates, or the coincidence argument, produce
repairs without any strengthened Ramsey difference.
