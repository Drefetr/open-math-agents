# A Ramsey template without disjoint centre rows

The inverse Ramsey bound of [FreeCopies](FreeCopies.md) survives
overlaps. One may also choose the primary indices **after** seeing
all the demands. We give a counting bound over legal placements,
then a physical family in which the template has to meet the exact
Ramsey threshold although every centre has a shared contact.

## 1. The bill for choosing the indices

Let $G$ be four-clique-free with safe cap $C$ and order $L(C)$,
the maximum possible. A safe set avoids triangles and edges with
no tip. Open independent centres $D$ and one hub $h$ anticomplete
to them, delete also $Y$, and call the remainder $W$. Set
$q=|Y|+2$. Keep one second copy per centre, with rows $Q_i$
satisfying the hub payment hypotheses of [FreeCopies §1](FreeCopies.md).
In detail, each $G[Q_i]$ is triangle-free with every edge already
tipped in $G$. A row passes on $T$ if $T$ misses its induced
isolates and contains no induced edge of the row. Test exterior
safety with all second copies and all primary rows
$R_i=N(i)\cap W$ supplying tips. A passing $Q_i$ must imply a
passing $R_i$ and permission to add $h$ to $T$ in the original
graph. Write $K(T),I(T)$ for indices passing the second and
primary tests respectively.

Choose **any** reservoir $P\subseteq D$ of $r\ge q$ possible
primary indices. All second copies stay, including those outside
$P$. On $P$ let $F$ join pairs with intersecting primary rows.
Fix a triangle-free template $J$ on $q$ vertices with independence
number at most $a$. Put
$$
                B=2\Delta(F)\Delta(J).
$$
Assume $r>B$. For $2\le j\le a$ let $u_j$ count independent
$j$-sets in $J$. Collect the distinct $j$-subsets of $P\cap I(T)$
over all tested $T$ with $K(T)\ne\varnothing$ and
$$
 p(T)=C-|T|-|K(T)|=j-1.
$$
Write $n_j$ for their number. Then
$$
 \boxed{\displaystyle
    \sum_{j=2}^a n_j u_j
       \min_{0\le t\le j,\ t\le r-B}
       \frac{\binom jt}{\binom{r-B}t}\ \ge 1.}                 \tag{1}
$$
In particular at least one of these demands occurs. If $r-B\ge a$
the factors can simply be taken as $1/\binom{r-B}j$.

**Ramsey consequence.** Let $M(a)$ be the maximum triangle-free
order at independence at most $a$, and take $a$ least with
$q\le M(a)$. Any $q$ vertices of an extremizer give a template
of maximum degree at most $a$, since every neighbourhood is
independent. Thus $r>2a\Delta(F)$ suffices to force one original
safe set $T\cup I(T)\cup\{h\}$ of deficit $d$ with
$$
 d+|I(T)-K(T)|\le a-2,\qquad
 |I(T)\cap P|\ge 2+d+|I(T)-K(T)|.
$$
There need be no independent $q$-set in $F$. When $q=2$ the
empty sum forbids this regime. For arbitrary $q$ the result
applies separately to every reservoir, with exactly the same
exterior tests.

## 2. Switching and the common graph

Pad $J$ to $r$ positions by isolated dummy positions. A bijection
to $P$ is legal if no template edge maps to an edge of $F$.
First minimize the number of violations. If $uv$ violates,
exchange the image of $u$ with that of a position $w$.
At most $\Delta(J)\Delta(F)$ positions have image in the
$F$-neighbourhood of some image of a neighbour of $u$.
At most that many have a neighbour whose image is adjacent
in $F$ to the old image of $u$. Both lists count $u$. Also exclude
every violating neighbour of $u$, since swapping along a
violating edge leaves it in place. This fits the budget.
Indeed if there are $l$ violating neighbours of $u$, each of their
neighbourhoods contributes $u$ to the second list. Thus
that list has size at most $\Delta(J)\Delta(F)-l+1$.
Excluding all $l$ violating neighbours and counting $u$ only
once still costs at most $B$. A remaining swap creates no
violation and removes $uv$, a contradiction.

Now choose a uniformly random legal bijection. Even conditional
on $i$ fixed images of positive probability, an unfixed position
takes any particular image with probability at most
$1/(r-B-i)$ when the denominator is positive. Indeed from
each solution with the prescribed extra image, exchange its
position with any unfixed position outside the two lists.
The edge between swapped positions, if present, stays legal.
This gives at least $r-B-i$ solutions, allowing the identity.
The result identifies the swap by locating the prescribed
image, so all the counted outputs are distinct.

Consequently a given independent $j$-set of positions maps
onto a given collected $j$-set with probability bounded by
the factor in (1). Expose any $t$ of those positions. Their
images must all lie in the prescribed set, giving at most
$(j)_t/(r-B)_t$ by successive conditioning, using falling
factorials. Minimize over $t$.

Install only the $q$ real primaries, on the assigned indices,
with graph $J$. The order gain is one. Their contacts across
edges are disjoint by legality. Removing unused primary tips
can only restrict safe exterior sets. Every output exterior
selection $T$ can return $I(T)$ in $G$, and also $h$ when
$K(T)$ is nonempty. When $K(T)$ is empty even all passing
primaries fit. Otherwise $p(T)=1+d+|I(T)-K(T)|\ge1$.
An excess requires at least $p(T)+1$ independent positions
mapping into $I(T)$. Maximum order forces this for every legal
placement. The union bound proves (1). Counting distinct
index sets is enough even when their supporting maxima differ.

## 3. Reusing centres and pricing a smaller-cap remainder

In fact allow a probability distribution $w$ on **any** nonempty
pool of indices. Let $F$ again record row intersections, and put
$$
  \beta=\max_{i:w_i>0}\sum_{l\in N_F[i]}w_l,\qquad
  \eta=1-\Delta(J)\beta.
$$
Use closed neighbourhoods to disallow adjacent equal indices,
even for empty rows. Suppose $\eta>0$. For each $2\le j\le a$
form the family $\mathcal A_j$ of ordered $j$-tuples **with
repetition** lying in a common $I(T)$ for a test with
$K(T)\ne\varnothing$ and $p(T)=j-1$. Count each tuple once.
Then
$$
  \boxed{\displaystyle
       \sum_{j=2}^a u_j\,w^{\otimes j}(\mathcal A_j)/\eta^j
                       \ge 1.}                                  \tag{3}
$$

Indeed assign indices to the positions of $J$ in any fixed
order. At each step sample from $w$ conditioned to avoid
the closed neighbourhoods of the indices of already placed
neighbours. The allowed mass is at least $\eta$. Install a
fresh primary at **every** position with the assigned row.
Two positions using the same index are never adjacent, and
replication adds no exterior supports beyond the full test.
The excess argument of Section 2 therefore applies verbatim
to positions. For any fixed independent $j$-set of positions
the probability of a particular ordered tuple is at most
the product of its weights divided by $\eta^j$, by successive
conditioning even with intervening placements. This proves
(3). In particular a uniform pool of size greater than
$a(1+\Delta(F))$ suffices for the inverse Ramsey deficit
conclusion, **counting positions**. The original safe set need
not contain that many distinct centres.

The exposure order offers a refinement of (3) and (4) below.
Write $b_v$ for the number of earlier neighbours of position
$v$. Provided every $1-b_v\beta>0$, replace $u_j/\eta^j$ by
$$
    \sum_{A\text{ independent in }J,\ |A|=j}
                      \prod_{v\in A}(1-b_v\beta)^{-1}.
$$
This uses the actual lower bound at each step of the same
assignment. Thus the maximum degree in the positivity
condition can even be replaced by degeneracy, by reversing
a minimum-degree peeling order.

### A direct application without a hub

At the least failing cap $C$, let $H$ be any four-clique-free
remainder at cap $c<C$, with $k=M(c)-|H|\ge0$. For example
one may use a finished [trace join](TraceJoins.md). Now set
$q=k+1$, use any triangle-free template $J$ of order $q$,
and distribute weight over independent rows $R_i$ in $H$.
Keep the same definitions of $F,\beta,\eta$. For a set $U$
of vertices put
$$
 f(U)=c-\max\{|T|:T\text{ safe in }H,\ T\cap U=\varnothing\}.
$$
All tips in $H$ count. For $j$ independent draws write $U_j$
for the union of their rows. When $\eta>0$,
$$
      \sum_{j=1}^{\alpha(J)}
        u_j\,\Pr[f(U_j)<j]/\eta^j\ \ge 1.                     \tag{4}
$$
Otherwise the same sequential assignment gives one placement
where every independent set of positions sees a union with
price at least its size. Attach the template directly to $H$
on those rows. Every new contact is bare. Any selected positions
are independent and the exterior misses their union, so the
output has cap at most $c$ and order $M(c)+1$, impossible.
This proof also works at $c=C$ with slack measured from $L(C)$.

For instance if every row has price at least $a-1$ and
$\alpha(J)=a$, only the last term remains. At least
$\eta^a/u_a$ of the product mass must have a **single** safe
selection of size at least $c-a+1$ missing all drawn rows.
In particular if every row costs at least $a$, every distribution
must have $\Delta(J)\beta\ge1$. These statements require no
independence between the actual maximizing selections.

## 4. A paid opening with a sharp independence requirement

Take $q\ge3$, $1\le a<q$ and any overlap graph $F$ on $q$
centres. Start with a triangle $h,c,e$. For each edge of $F$
give its ends a common neighbour with a private leaf. Give
each centre $i$ two additional neighbours $x_i,y_i$. Put
$q-a+1$ independent points $Z$ complete to the $y_i$.
Finally add $q-2$ points $Y$, each adjacent to $h$ and every
$x_i$, each with its own private leaf. Add no other edges.
Only the triangle has marked edges.

Let $m=|E(F)|+|Y|$. The cap is $C=2q+m+2$. Indeed with
$t$ centres selected the centres and $x_i$ contribute at
most $q$, the $y_i$ and $Z$ at most $\max(q-t,q-a+1)$,
the pendant pairs at most $m$, and the triangle at most two.
This gives the stronger upper bound
$$
                      C-\min(t,a-1).                            \tag{2}
$$
Taking all $x_i,y_i$, the pendant leaves and $h,e$ attains
the cap.

Delete $Y$ and use $Q_i=R_i\cup\{c\}$. Passing $Q_i$ pays
the hub since $c$ hits the remaining link edge. The common
deletion is necessary for this local row guarantee if only
points of $Y$ may be deleted. In fact any surviving $y\in Y$
and $x_i$ are both mandatory exclusions on singleton tests
for $h$ and $i$ respectively. Both would have to be isolates
of the same row despite their adjacency.

For any test with $K(T)\ne\varnothing$ we have $I(T)=K(T)$,
and (2) gives $p(T)\ge1+\min(|I(T)|,a-1)$. Thus any legal
triangle-free template of independence at most $a$ works.
Conversely take $T$ consisting of all pendant leaves, $Z$
and $e$. It is safe in the actual output, all rows pass,
and $p(T)=a$. Taking all second copies and an independent
set of primaries proves necessity. Hence for this opening
the exact question is whether the complement of $F$ contains
a spanning triangle-free graph of independence at most $a$.

In particular take $q=M(a)$, $a\ge2$, and let $F$ be a matching
covering all but at most one centre. Then $q>2a$ by a pentagon
and $a-2$ disjoint edges. The switching theorem gives the
required placement, gaining one vertex. No $q$ disjoint rows
exist. To have every centre share a contact one can instead
take $q=2a+2$ for $a\ge4$ and a perfect matching, using two
pentagons and $a-4$ edges as template. The strict gain proves
these controls are below maximum order. They demonstrate the
price of this prescribed opening only.

The [checks](overlap_placement.py) test the conditional counts,
the physical construction and its excessive selections. A
universal proof would still have to force affordable rows with
sufficiently few simultaneous demands, or exploit the demands
when every placement fails.
