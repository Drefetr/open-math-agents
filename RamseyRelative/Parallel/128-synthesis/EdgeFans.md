# Five-cycles forced at a bare edge

At a bare edge $pq$, a three-colourable opposite link forces
five-cycles through prescribed parts of the marked link at $p$.
For every marked spoke, either it reaches all three colours
by five-cycles, or some adjacent spoke reaches two colours in
one component, or the two spokes reach a common bare last step.

At maximum order with the usual ties we obtain a second result.
If an edge erasure leaves a pair at distance five, **both**
remaining links of the pair need at least four colours. This
includes the case where the erased edge stops short of one end.
[ReturnJoins §4](ReturnJoins.md) required this of at least one.

## 1. Testing every marked spoke next to a bare edge

Let $G$ minimize marks at its order and safe cap bound $c$ among
four-clique-free graphs. A safe set avoids bare edges and triangles.
Write
$$
 A=N(p)-\{q\},\qquad B=N(q)-\{p\}
$$
for a bare edge $pq$. These sets are disjoint. For $a\in A$ put
$$
 D_a=\{b\in B:N_G(a)\cap N_G(b)\ne\varnothing\}.
$$
These are precisely the last steps of simple paths $p,a,z,b,q$,
since neither $p$ nor $q$ can be the middle point. Chords are allowed.

Fix any marked spoke $px$ and let $Z=N(p)\cap N(x)$, an independent
subset of $A$. Choose an independent $I\subseteq B$ and, **separately
for each** $t\in Z$, an independent $J_t\subseteq B-I$.
Then some safe $(c+1)$-set $W$ in $G-px$ contains $p,x$ and
at least one point of $Z$. It satisfies
$$
 q\notin W,\qquad W\cap I\subseteq D_x,\qquad
 W\cap J_t\subseteq D_t\quad(t\in W\cap Z).                 \tag{1}
$$
Furthermore $W-p$ is an original maximum and $W\cap B$ contains
a blocker of $q$, either an originally bare neighbour or an edge of $B$.

Indeed erase $px$. Add the contacts from $x$ to $I-D_x$ and from
each $t$ to $J_t-D_t$ wherever absent. They have no old common
neighbour. At a source the targets are independent, and at a target
the sources are independent by disjointness from $I$ and independence
of $Z$. No new triangle occurs. An already present requested contact
is bare too. This is the simultaneous veto of
[ThreeVetoes](ThreeVetoes.md) with individual tip rows.
Strict mark loss gives an excess $W$ in the output. It was safe
after erasure, so its only possible old violations are triangles
through $px$, and some such triangle occurs. The bare edge $pq$
excludes $q$. Now $W-p$ must block $q$, proving the claim.
Conversely every erasure witness satisfying (1) survives these
additions, since erasing $px$ cannot remove a common tip between
$A$ and $B$ (neither $p$ nor $x$ can lose a relevant incidence
to a point of $B$ via this erasure, and $p$ misses $B$).

## 2. A connected obstruction with two last steps

Write $U$ for the originally bare neighbours of $q$ in $B$,
isolated in $B$. Choose an independent $I$ disjoint from $D_x$
containing $U-D_x$, with $B-I$ bipartite.
Then there is a **single** $t\in Z$ with the following property.
For every independent $J\subseteq B-I$ there is an erasure witness
as in §1 containing $t$, avoiding $I$, and missing $J-D_t$.
Otherwise choose a failing $J_t$ for every tip and apply (1).

Either $D_t$ meets $U\cap D_x$, or in some connected component
of $B-I$ it meets both shores. Indeed, if neither holds, choose
in each nontrivial component a shore missing $D_t$. Their union
together with $U\cap D_x$ is an independent $J$ missing $D_t$
and meeting every remaining blocker. This contradicts the witness
property. More precisely when the first alternative fails, for
every choice of one shore per nontrivial component, some witness
through this same tip contains a blocking edge whose chosen
endpoint is in $D_t$. The witness may depend on the choice.

Suppose $B$ is three-colourable. Properly colour $B-U$ with
three colours, allowing empty classes. If $D_x$ misses a colour,
take that class together with $U-D_x$ as $I$. Thus for **every**
missed colour there is an adjacent tip $t$ sharing a bare last
step with $x$ or reaching both other colours in the same connected
two-colour component. Consequently the marked link at $p$ is
dominated by its vertices with at least two last steps together
with endpoints of link edges sharing a bare last step. When $q$
has no other bare edges the second group vanishes.

At the other extreme, if $B$ consists entirely of bare neighbours,
take $I=B-D_x$ and every $J_t=D_x$. Now (1) forces a common last
step $b\in D_x\cap D_t$ for **every selected tip** $t$, since
a bare neighbour must occur. In particular every marked spoke
$px$ itself lies with $pq$ on a five-cycle.

## 3. Distance five after an erasure

Use the maximum-order graph at the least failure minimizing marks
and then bare edges. Suppose $H=G-e$ has $d_H(p,q)=5$.
By [ExchangeDiameter §§2–4](ExchangeDiameter.md), $e$ is bare
and, exchanging the ends if necessary, either $e=pq$ or $e=pb$
with $b\in N_H(q)$. Set $A=N_H(p)$ and $B=N_H(q)$. Both links
are nonbipartite by [ReturnJoins §4](ReturnJoins.md), applying
its deletion of $b$ in the second case. No point of $A$ has a
common neighbour in $H$ with any point of $B$.

If $e=pq$, all $D_a$ are empty. Section 2 in both directions
proves the result, since each side has a marked spoke.

Now suppose $e=pb$. There is a special two-step route from every
$a\in A$ to $b$ via $p$. We give separate vetoes to handle it.

**Testing $B$.** Suppose $B$ is three-colourable. Let $I$ be
the colour containing $b$, $J$ a second colour, and place all
isolates other than $b$ in $J$. Erase a marked spoke $px$ with
$x\in A$, and write $Z=N_G(p)\cap N_G(x)\subseteq A$.
Request the following complete contacts:
$$
                 p\to I-\{b\},\qquad x\to q,\qquad Z\to J.
$$
There is no old common tip. For $p$ this uses independence from
$b$ inside $I$ and the distance in $H$. For $x,q$ it uses
$d_H(x,q)\ge4$ and neither is incident to $e$. For $Z,J$ the
exceptional point $b$ is avoided. The two shores of each request
are independent and the requests are vertex-disjoint. Hence
every contact is bare. An excess must contain $p,x$ and a tip,
so misses $b,q,I,J$. Dropping $p$ gives an original maximum
unable to block $q$, impossible.

**Testing $A$.** Suppose $A$ is three-colourable. Let $I,J$
be two classes with all isolates in $I$. If $qb$ is marked,
erase $qb$ and put $Z=N(q)\cap N(b)\subseteq B-\{b\}$.
Request $q\to I$ and $Z\to J$. These contacts are bare by
distance in $H$ and avoidance of $b$. An excess contains
$q,b$ and a tip, hence misses $p,I,J$. Drop **$b$**.
The resulting original maximum cannot block $p$.

If $qb$ is bare, erase any marked $qy$ with $y\in B$.
Now $y$ misses $b$, and $Z=N(q)\cap N(y)$ avoids $b$.
Request $q\to I$, $Z\to J$, and $y\to p$. The last request
has no common tip since $y$ misses $b$ and all of $A$.
Again these disjoint requests give bare contacts. An excess
contains $q,y$ and a tip and misses $b,p,I,J$. Dropping $q$
leaves an original maximum unable to block $p$. This finishes
both directions.

The argument does not exclude distance five with both links
of higher chromatic number, or give a universal descent.
[Checks](edge_fans.py) test the erasures and contacts directly.
