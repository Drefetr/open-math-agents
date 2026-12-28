# Seven sites of independence three

**Result.** There are nine site graphs. Section 2 gives a necessary and
sufficient condition for at least one of them to admit a repair with
arbitrary exterior rows. Five independent sets determine two lists of demands.
The obstruction is that the two families of independent transversals
are cross-intersecting for every admissible choice, including both
settings of one optional edge. Section 3 gives simpler tests on actual
shore rows, including a packing obstruction on *every* outside support.

For [Components/Obstruction](../../Components/Obstruction.md) the cost is
**zero**. On either sign we can even keep all six old vertices and every
old pair. The new vertex can copy one link row and see just two old boundary
vertices. Alternatively one exterior point per class suffices (§4). The general
existence assertion for signed hosts remains open.

Base and reference are both `abf2f98c4966e44b27619648dad3607abbbc4330`.
Refreshing `research/ramsey-relative-recurrence` gave zero commits and
zero file changes relative to the reference. This directory belongs to
`research/rr-06-topology`.

## 1. Exact tests and catalogue

Use the one-bare alternating root of [Split](../../Alternating/Split.md)
on a K₄-free host of safe cap $C=b+1\ge4$. Safety forbids ambient bare
edges and triangles. An edge is marked if it belongs to an ambient
triangle and bare otherwise.
Both sides keep the bare edges and the good signing splits each surviving triangle.
Delete the root, its bare neighbour $p$ and the alternating four-cycle
to obtain the $N-6$ labels $P$. Work on **one** side at a time with
$J=H[P]$. It is triangle-free and $\alpha(J)\le b$ since the root
can be added to every independent exterior set. Tops and nears mean
independent sets of sizes $b,b-1$, respectively, even for empty lists.

Write $A,A'$ and $D,D'$ for the two pairs of shore rows, with retained
matching $AD',A'D$ (we use row names also for vertices when unambiguous).
Each is independent and hits all tops. Each shore hits all nears jointly.
Indeed an avoiding trace could gain the root and the relevant vertex or
shore safely. The spokes are marked, shore mates are nonadjacent, and
a triangle through a vertex missing the trace in this sign would be
monochromatic. Matched rows are disjoint. There is no identification of
independent sets between signs. All later cap checks use graph independence
in the constructed graph. An extension has order $|P|+7=N+1$ and
keeps $J$ induced. The question assumes a bipartite top transversal
outside the two rows of each shore on each sign. We explicitly flag
where we need the stronger restriction that none of these regions
contains an independent top transversal.

Let $D_0$ be the site graph and $R_i\subseteq P$ its rows. Triangle
avoidance is equivalent to triangle-free $D_0$, independent rows and
disjoint rows on every site edge. For an independent $S$ of sites, the
exact largest size using exactly these sites is
$$
 |S|+\alpha\left(J\left[P-\bigcup_{i\in S} R_i\right]\right).
$$
Thus for a cap of $C$ all these quantities must be at most $C$.
In particular, all neighbours of a site form an independent set, giving
$|R_i|+\deg_{D_0}(i)\le C$. For the
[direct graph](../../Private/Seven.md) this gives $|Y|\le m$,
$|V|\le m-1$ for $m=b-2$, since the degrees are 3 and 4. Its nonedge
$yv$ forces $Y\cup V$ to hit all tops. Both rows avoid $X\cup X'$
by the four incident edges, so their union has size at most $2m-1$
even after changing anchors. Its independent four-set $xzuw$ still
requires the full $b-2$ test. More generally each independent $k$-set
of sites needs its union to hit rank $C+1-k$ whenever that rank is
nonnegative, and $k>C$ already fails.

For $\alpha(D_0)=3$, an independent exterior set $I$ of size at most
$b-2$ is automatic. Put $B(I)=\{i:I\cap R_i\ne\varnothing\}$.

* For a **top**, the remaining sites must be a clique. The minimal hit
  patterns are precisely the complements of the edges in its table row.
  No graph here has an isolate, so its maximal cliques are exactly its
  edges. For example class 1 edge 01 gives pattern 23456.
* For a **near**, $B(I)$ must hit all independent triples of $D_0$.
  The last column lists the inclusion-minimal possibilities. A pattern
  means hitting every site in the string. Any one pattern suffices.

| Class | Labelled copies | Edges (complement each in 0123456 for tops) | Minimal near patterns |
|---|---:|---|---|
| 1 | 252 | 01 02 13 24 34 56 | 56 012 013 024 134 234 |
| 2 | 2520 | 01 02 03 14 25 36 45 | 36 012 014 025 126 145 146 245 256 |
| 3 | 360 | 01 02 13 24 35 46 56 | 012 013 016 024 025 056 134 135 146 234 235 246 356 456 |
| 4 | 2520 | 01 02 03 14 15 24 26 56 | 03 34 124 145 156 246 256 356 |
| 5 | 2520 | 01 02 03 14 15 24 36 56 | 24 013 015 023 025 036 134 145 156 256 346 356 |
| 6 | 1260 | 01 02 03 14 25 36 45 46 | 25 36 012 013 014 126 135 145 146 |
| 7 | 1260 | 01 02 03 14 15 24 25 36 46 | 15 25 013 014 023 024 036 146 246 346 356 |
| 8 | 2520 | 01 02 03 14 15 24 26 35 56 | 03 14 34 016 026 156 246 256 356 |
| 9 | 630 | 01 02 03 14 15 24 25 34 36 56 | 01 02 14 24 036 156 256 346 356 |

**Exhaustion.** [topology.py](topology.py) adjoins vertices in label
order. Earlier neighbours must be independent, hence of size at most
three. Earlier nonneighbours must contain no independent triple. These
conditions exclude exactly new triangles and new independent fours.
Every allowed graph follows a unique branch. Each has an independent
triple, as is checked directly. Repeatedly remove the entire orbit of
the lexicographically first remaining edge list under all $7!$
permutations, checking containment of the orbit before removal.
This partitions 13,842 graphs. All $2^7$ masks are tested against the
independent pairs and triples, discarding supersets of earlier hits.

**Boundary check.** The eight edges in
[Boundary §1](../../Alternating/Boundary.md) give class 6. Substitute its
class neighbourhoods $123,024,345,0$ for $X,Y,Z,T$. All 16 choices give
minimal patterns empty for cap three, $X,Y,ZT$ for cap two, and
$XYZ,XZT$ for cap one, agreeing with that construction.

Here is a strengthening of Boundary §2 for restricted support $B\subseteq P$.
If a near has just one label in $B$, that label's site neighbourhood
must itself be an independent transversal of the triples. The only
possibilities, including nonminimal ones, are

| Class | All independent triple transversals |
|---|---|
| 2 | 126 |
| 4 | 34 345 346 |
| 6 | 126 135 |
| 8 | 34 346 |
| Others | none |

In each nonempty line they have a common site. Consequently **all**
labels forced by singleton near projections must lie in a single row
and be independent in $J$. In every line two nonadjacent sites lie
outside the union of these patterns. Their rows use only unforced
labels and jointly hit all tops. This restriction applies to arbitrary
site graphs too if $\alpha(J[P-B])\ge b-2$, since then an independent
four is impossible. It gives no right to discard contacts outside a
preferred library when testing unrestricted rows.

## 2. One obstruction for all nine graphs

**Two-list theorem.** For any triangle-free $J$ with $\alpha(J)\le b$,
the following test succeeds exactly when some triangle-free seven-site
extension of independence cap $C$ over $J$ has $\alpha(D_0)=3$.
It does not require a host, anchors, or outside hypotheses.

Use names $1,2,3,u,v,r,s$ independent of the catalogue labelling.

1. Choose five independent exterior rows for $1,2,3,u,v$, allowing
   repetitions and empty rows. Build a bipartite site graph $B$ between
   $123$ and $uv$, putting in exactly the cross edges with disjoint
   rows. Require $1u,3v$, and either $2u$ or **both** $3u,2v$.
   Every independent pair of $B$ must jointly hit all tops and every
   independent triple all nears.
2. Set $N_r=\{1\}$. Try $N_s=\{2\}$ and $N_s=\{2,3\}$ separately.
   For $i=r,s$ let $Q_i=P-\bigcup_{j\in N_i} R_j$. Form $\mathcal F_i$
   by taking

   * every top missing the row of **some** vertex in $B-N_i$,
   * every near missing the two rows of **some independent pair**
     in $B-N_i$.

3. Let $\mathcal H_i$ be the independent subsets of $J[Q_i]$ hitting
   every member of $\mathcal F_i$. Success means there are
   $R_r\in\mathcal H_r,R_s\in\mathcal H_s$ with $R_r\cap R_s=\varnothing$.
   Use edge $rs$ and attach $r,s$ to their respective $N_i$.

Equivalently the obstruction on this sign is that **every** passing
five-row choice and both choices of $N_s$ give cross-intersecting families
$\mathcal H_r,\mathcal H_s$ (an empty family suffices). The common
demands include all tops missing either $u$ or $v$ and all nears
missing both. Each needs two distinct hits in these last two rows.
In particular it is enough to retain inclusion-minimal transversals
in the two lists.

**Proof of the site description.** For classes 1 through 9 respectively,
the following strings give $123uvrs$ in catalogue coordinates.

~~~text
0351624  0461325  0542613  1234056  0541236
0562314  0451236  2134065  3120465
~~~

In each string the first three sites are independent. The last four
induce only $rs$. The edges to $r,s$ have exactly the prescribed form
and the first five satisfy the required cross-edge conditions. These
claims can be read directly from the edge lists. For an existing
solution fill in any missing $123$ to $uv$ edges **only** when their
rows are disjoint. No triangle can appear since that part is bipartite
and neither $r$ nor $s$ sees $u,v$. Adding these edges can only reduce
the independent-set demands. We have not assumed that a maximal
triangle-free graph admits the old rows.

Conversely, the prescribed attachments never make a triangle, since
$N_r,N_s$ are disjoint independent sets. Each of $u,v,r,s$ sees
a member of $123$, and each of $123$ sees $u$ or $v$. This excludes
four independent sites split $3+1$ or $1+3$ across the two parts
(the last three would have to include $u,v$). For a $2+2$ split,
every nonadjacent pair in $uvrs$ has at least two different neighbours
collectively in $123$. For $ur$ use $2u$ or $3u$, and for the other
pairs use the compulsory edges. All four in $uvrs$ cannot be taken
because of $rs$. The triple $123$ remains independent.

Thus all independent pairs and triples wholly on $B$ have been tested.
Any other such set has exactly one of $r,s$. Deleting that site gives
precisely a singleton or pair defining its demands. The two row
domains and their disjointness give exactly the remaining triangle
conditions. This proves both directions.

**Splitting contacts.** One exact way to test step 3 is to take
maximal independent containers $M_i$ in each $J[Q_i]$ separately.
Use all of $M_i-K$ where $K=M_r\cap M_s$. For $i=r,s$, keep from
$\mathcal F_i$ only demands missing $M_i-K$, and intersect those
demands with $K$. Seek a subset of $K$ hitting the resulting $r$ list
whose complement hits the $s$ list. An empty demand kills this container
pair. This loses nothing when all pairs of containers are allowed.
Any successful rows extend separately to such containers, and the
unclaimed overlaps can be distributed without losing their hits.
This step takes place *after* the first five rows are fixed.

### A necessary test before choosing any topology

For a near $I$, let $k$ be the number of labels extending it to a top.
These form a clique, so $k\le2$. Every extension of the kind in the
theorem satisfies
$$
                         |B(I)|\ \ge\ 2+k.
$$
Indeed the available graph $D_0-B(I)$ has independence at most two,
so has at most five sites. On six sites, three neighbours at one vertex
give a triple, and otherwise three nonneighbours contain a nonedge.
Each extending label must remove an independent set of available sites
leaving a clique, hence at most four sites were available if $k>0$.
On four sites the possibilities with both clique and independence
numbers at most two are $2K_2,P_4,C_4$. Only the path allows such a
removal and it forces the two ends. For $k=2$ the extending labels
are adjacent, so cannot remove a common site. This proves the bound.

Every top $I$ can in fact assign **five distinct hit sites** to their
contacts in $I$ using each label at most twice. After removing one
label the remaining near hits at least three sites by the preceding
bound. Removing two labels still leaves a hit, since otherwise a
support of at most two labels on this top would make them forced by
its one-point deletions, contrary to the last table of §1 (one label
alone cannot hit five sites). Here apply the forced-label argument to
the top and its deletions only. With zero removals at least five sites
are hit. These bounds are Hall's inequalities for five matches to
doubled labels. For each subset $S\subseteq I$ its union of neighbours
has size at least $5-2|I-S|$. Equivalently give the $2b$ copies another
$2b-5$ universal dummy sites and match all copies. As a row-free
consequence,
$$
              \sum_{q\in I}\min(2,C-\deg_J(q))\ge5,
$$
by independence of the completed neighbourhood of each exterior label.

## 3. Using the old rows

The following constructions work with or without independent outside
transversals. Either sign and either order on either shore may be used.

### Repeat one anchor and pack two disjoint rows

Take any independent $Y,V\subseteq P-(A\cup A')$ with $L=Y\cup V$
hitting all tops. In particular take the two classes of an outside
bipartite transversal, with arbitrary component flips. An isolated
point may also be used in both rows. Form just one residual family
$$
 \mathcal F(Y,V)=
 \{I\text{ top}: I\cap Y=\varnothing\text{ or }I\cap V=\varnothing\}
 \ \cup\
 \{I\text{ near}: I\cap L=\varnothing\}.
$$

**Packing criterion.** If this family has two disjoint independent
transversals $R,S$ in $P-A$, there is a repair. Only the repeated
anchor is excluded from these rows. Both can use contacts of $A'$.
Use §2 with
$$
      (R_1,R_2,R_3,R_u,R_v,R_r,R_s)=(A,A,A',Y,V,R,S),
      \qquad N_s=\{2\}.
$$
All six base cross edges are present, giving class 7. The triple on
the first three sites hits nears by the shore condition, as do $r23$
and $s13$. The only remaining triples are $ruv,suv$. For tops the
only pairs without an anchor are $uv,ru,rv,su,sv$. This proves the
criterion, including necessity for this assignment with this edge list.

Thus **a failure of all nine graphs forces the packing number to be
at most one** for both excluded anchors, every choice of the outside
parts and every orientation. Here this means no disjoint pair, allowing
the empty row twice for an empty family. This obstruction has a
one-rank formulation. In $J-Y$ add a vertex adjacent to $V-Y$,
and in $J-V$ add one adjacent to $Y-V$. Both graphs are triangle-free
of cap $b$ since the exterior outside $L$ has cap $b-1$. The family
above consists exactly of the exterior parts of their independent
$b$-sets. One needs the *same* two independent rows of $J$ for these
two lists.

For instance suppose $D,D'$ are disjoint. One can use $R=D'$
and try $S=(D-A)\cup W$. It suffices that $D'$ meet the residual
nears, that $W$ avoid $A\cup D'$ and be independent together with
$D-A$, and that $W$ hit the members of $\mathcal F(Y,V)$ missed by
$D-A$. Every residual top needing $W$ admits an opposite triangle
witness at $c$ as below. Only if every required hit is available in
this way can one restrict $W$ to those witnesses. Residual nears
missing $D-A$ need a separate check.

### Two trimmed rows and a shared witness row

Name the missing pair $ac$ with rows $A,D$, respectively. In the
following **different labelling** use the class 8 graph
$$
  03,\ 04,\ 05,\ 14,\ 15,\ 16,\ 25,\ 26,\ 36,
 \qquad (R_0,\ldots,R_6)=(X,A,A',D,D',Z,R).
$$
Choose independent rows with
$$
 X\subseteq P-(D\cup D'),\qquad Z\subseteq P-(A\cup A'),\qquad
 X\cap Z=\varnothing,\qquad R\subseteq P-(A\cup A'\cup D).
$$
These are precisely the additional triangle conditions. The exact
remaining requirements are
$$
 \begin{array}{ll}
 \text{tops} & X\cup R,\quad Z\cup R\quad\text{each hit all},\\
 \text{nears} & D'\cup Z\cup R\quad\text{hits all}.
 \end{array}
$$
Indeed the nonedges without old rows are $06,56$ and the independent
triples are $012,123,234,345,456$. Only the last has no full shore.

There are two useful ways to choose the three rows.

* Take $Z,R$ from an outside bipartite transversal, putting the
  contacts in $D$ on the $Z$ side. This is possible exactly when
  within each component those contacts occupy at most one colour.
  Check the near test. Now $X$ need only be independent off
  $D\cup D'\cup Z$ and hit the tops missed by $R$. One may trim
  $Z,R$ or enlarge them subject to the displayed tests.
* Put $K=A\cap D$, $X=A-K$, $Z=D-K$. Now the only problem is an
  independent $R$ in the displayed region hitting the tops missed
  by $A-K$ or $D-K$, and the nears missed by $(D-K)\cup D'$.
  This demands no partition of $K$ between the two old vertices.
  Both full original incidences survive at sites 1 and 3.

In the second choice **every residual trace has an opposite witness**.
For a demand at $w=a$ or $c$ let $u$ be the other endpoint. Insert
the old root and $w$ into the top, or the root and $c,c'$ into the
near. This would exceed the safe cap. Contacts at $w$ in the chosen
side all lie in $K$ and are marked through $ac$. No bare conflict
is possible. A triangle must occur at $w$ with two trace vertices
$h,j$ since the root misses $P$ and the shore mates are nonadjacent
and the companion row misses the near. Its exterior edge is opposite,
so at least one chosen spoke $wh$ has $h\in K$. The other endpoint
$j$ cannot see $u$ by K₄-freeness, hence $wj$ is also opposite.
Thus $j\notin A\cup D$. For fixed $w,h$ the possible $j$ are
host-independent as common neighbours of $w,h$.

Consequently one may use any independent selector of these witnesses
avoiding $A'$ for $R$. In particular a single centre and endpoint
covering the demand list with allowed witnesses suffices. Neither
avoidance of $A'$ nor independence across centres or endpoints is
automatic. Conversely failure of this *selector* only excludes that
choice of contacts. One can also add individual witnesses to $X$ or
$Z$ when their own independence and disjointness tests permit it,
then cover just the remaining traces with $R$. To allow arbitrary
$X,Z$ at fixed $R$, apply the splitting test of §2 on their indicated
domains, with the same top demands (tops missed by $R$) and the extra
near demands for $Z$ (nears missed by $R\cup D'$).

### Cover a missing pair, including blocked contacts at $p$

Here is another necessary obstruction, directly on the supplied host
rows. Write $E=N_H(p)\cap P$, and let $\mathcal Q$ consist of nears
missing $A\cup D$. Every member meets $E$ since otherwise it could
take $p,a,c$ on this side. Define
$$
    U_A=P-(D'\cup N_J(A)),\qquad U_D=P-(A'\cup N_J(D)),
$$
where $N_J(S)$ is the union of open neighbourhoods. If two independent
sets $L_A\subseteq U_A,L_D\subseteq U_D$ jointly hit $\mathcal Q$,
there is a repair. They can overlap, or one may split a bipartite
support meeting $\mathcal Q$ between the two domains. For a fixed
support the test is just whether each connected component admits one
of the two flips respecting the domains. A point outside both domains cannot be used.

Indeed put $A_0=A\cup L_A$, $F=D\cup L_D$. The two rows are independent,
remain disjoint from their respective matched rows and now jointly hit
every near.
Use the following class 4 graph and rows, obtained by writing out the
[two-completion construction](../../DegreeThree/Transversals.md) at
the new vertices of [Split §1](../../Alternating/Split.md).
$$
 \begin{gathered}
    02,\ 15,\ 16,\ 24,\ 25,\ 34,\ 35,\ 46,\\
    (F,A_0,\varnothing,F,A'-D',D'-F,D').
 \end{gathered}
$$
Disjointness on these edges follows from the displayed differences
and $A_0\cap D'=F\cap A'=\varnothing$. Every independent pair
contains a top row or is 45, whose union contains $A'$. Triples
$013,014,123$ contain $A_0,F$ and $036,045,056,236$ cover $F\cup D'$.
These are all the independent triples.

In particular try the two sets $E\cap U_A,E\cap U_D$. Both are
independent. Hence **failure of all nine graphs** requires, on every
missing pair of each sign, a single near $I$ missing $A\cup D$ with
$$
 \varnothing\ne I\cap E
 \ \subseteq\ (D'\cup N_J(A))\cap(A'\cup N_J(D)).
$$
This forces simultaneous blockage at both ends for *all* $p$-contacts
of that trace. It is stronger than just requiring a near missing the
pair and allows $E$ to overlap the old rows.

The same row formula gives a trimming test. Instead take disjoint
$A_0\subseteq A,F\subseteq D$, both top transversals. Change the
edges by removing 15 and adding 01 and 13, giving class 8. Again 45
covers $A'$ and the edge disjointness tests hold. The complete triple
list is now $036,045,056,145,236$. Thus it suffices that
$F\cup D'$ and $A_0\cup(A'-D')\cup(D'-F)$ each hit every near.
In particular the latter union contains $A_0\cup A'$, but the extra
points of $D'-F$ can pay for some losses at $A_0$. This keeps both
branches of Split within independence three.

## 4. Keep all six old sites in the planted family

**Induced extension criterion.** On the chosen sign name the vertices
$0,1,2,3,4,5$ in order root, $p$, the two retained spoke endpoints,
and their respective matched partners. The old site edges are
$$
              01,\ 02,\ 03,\ 24,\ 35 .
$$
Use $E$ for the row of $p$, and $B_4,B_5$ for the last two rows.
Assume **no independent top transversal outside $B_4\cup B_5$**.
Then there exists an extension of the entire old signed graph by one
vertex, with independence three on the seven sites, **if and only if**
after possibly exchanging the two matched pairs there is an independent
$T\subseteq P-(E\cup B_4)$ such that
$$
        T\text{ hits all tops},\qquad
        T\cup B_5\text{ hits all nears}.                       \tag{1}
$$
Sufficiency does not need the extra assumption.

**Proof.** The new site's neighbours among the old sites must form an
independent set meeting each old independent triple. It must contain
1, since otherwise we could take 1 and an unchosen endpoint from each
matching edge 24 and 35. Hence 0 is omitted, and 045 forces 4 or 5.
The new row hits every top by the nonedge with 0. Thus the extra
assumption forbids taking both 4 and 5. Say 4 is taken. Independence
of the new neighbourhood gives the domain of $T$, and $056$ forces
the near condition.

Conversely use exactly $16,46$ at new site 6 among the old sites,
with exterior row $T$. This gives class 2. Indeed the old six have
a perfect matching and every old independent triple contains 1 or 4.
The only independent triples using 6 are $056,236,256$. The first and
last pass by (1), the middle by the original shore test. Pairs using
6 pass by $T$, and all other sets already passed on the old sign.
There is no new triangle. This proves the claim, including the case
where a different successful extension used more site edges at 6.

### The case of an empty exterior row at $p$

Let $B_2$ be the row matched to $B_4$. Simply take **$T=B_2$**.
This works whenever $B_2$ misses $E$ and no near avoids $B_2\cup B_5$.
In particular it **always** works for $E=\varnothing$. Indeed every
near avoiding $B_2\cup B_5$ would have to meet $E$ by adjoining
$1,2,5$ in the old side. Matching gives $B_2\cap B_4=\varnothing$
and the original top test gives the rest of (1).

In [Components/Obstruction §2](../../Components/Obstruction.md)
$p$ sees only the root. This proves the zero-cost result on the
actual family immediately, for either choice of matched pair and
both signs. It uses neither the size of the forced support nor a
new safety assertion.

For a nonempty $E$, one may still **trim** the row of $p$. Given
$T$ disjoint from $B_4$ satisfying the two hit conditions of (1),
use $E-T$. This works exactly when it meets every near avoiding
$B_2\cup B_5$ or $B_3\cup B_4$, with $B_3$ the other spoke row.
Indeed the only independent triples containing 1 are $123,125,134,145$,
and all its independent pairs have a top row at the other end.
The two same-shore triples are already covered. Restoring every
permitted contact of $p$ only helps. If the row of $p$ is free one
may use any independent set off $T$ hitting the two indicated families.
This also gives an exact disjoint-transversal test for this fixed
seven-site graph with the other five sites unchanged.

### A sparse row on the planted family

Use the construction and proved trace bounds in
[Obstruction §§2–6](../../Components/Obstruction.md), including its
[separation lemma](../../Components/Separation.md), for sufficiently
large $h$. Here $E=\varnothing$. We give one $T$ that even works on
both signs, choosing in advance one vertex of each shore to play 4
when that shore does not have the retained spokes. The roles of
4 and 5 are sign-specific.

* Take one nondesignated point in each bulk class $X_+,X_-$.
* Take one filler in each target class, avoiding all four link-attached
  fillers.
* In each of the two path-forcing classes take one filler attached
  to the **other** vertex of its own shore, opposite the preselected
  vertex on that shore.

The choices can be made independent simultaneously. No prescribed
exterior edges occur between such candidates, and the added edges
are bare. In each prospective class there are $\Omega(n)$ choices
(in a path-forcing class roughly half the fillers). The $O(h^2)$
earlier choices rule out $O(h^5)=o(n)$ points by the added-degree
bound of Obstruction §6. This proves the greedy choice and avoidance
of $B_4$ on the relevant sign.

Every top contains the chosen point of its dominant class. A near
missing $T$ has spent its one unit of loss on that point. Check the
dominant class in the trace classification of Obstruction §4.

* In a bulk or target class the distinct designated point or attached
  filler for 5 survives.
* In the path-forcing class of 5 many other fillers attached to 5
  survive.
* In the opposite path-forcing class the 40-point core still contributes
  32, since core loss and filler loss subtract separately in (1) of
  Obstruction §2. The full core gives a triangle prohibiting 5. Its
  two exterior vertices belong to the near, so their edge is opposite.
  A chosen-colour spoke at 5 therefore hits the near.

This proves (1) separately on both signs. All four original rows,
$p$, the root and all old edges and nonedges are unchanged. The
$2m$-point forced support for the direct graph has no cost here.
The exterior row just built is allowed to meet the other member of
the non-spoke shore. In fact it meets that member in its path-forcing class.

A second proof directly tests §3 on **every orientation** of this
family. Take the two classes of $L_*$ from Obstruction §5. For each
of $R,S$ choose two distinct fillers per nonbulk class and two
nondesignated points per bulk class, avoiding $A$ and the other
row. The same greedy estimate applies. Both rows hit all tops and
nears since at most one filler or bulk point of the dominant class
is lost. Thus the repeated-anchor test works even with the full
outside support.

## 5. Separating the tests

### A nonmaximal graph is essential on abstract data

Take $P=012345$, $J$ with edges $01,02,03,14,15,24,35$ and $b=3$.
The tops are $045,123$ and the nears $04,05,12,13,23,25,34,45$.
Use $A=D=25$, $A'=D'=34$. This satisfies the individual, joint
and matching tests. The two outside points 0 and 1 are adjacent and
both compulsory, so there is a bipartite transversal but no independent
outside one. The direct graph fails even with arbitrary anchors since
$m=1$ forces $V=\varnothing$, $|Y|\le1$, impossible for disjoint tops.

Exactly one class works here, class 8. A certificate in a convenient
labelling is
$$
 E(D_0)=\{05,06,14,16,23,25,34,36,45\},\qquad
 (R_i)=(25,34,34,2,5,0,1).
$$
The rows are independent, disjoint on edges and pass the pair and
triple tests. The only triangle-free edge addition is 12, whose rows
coincide and are nonempty.

**Proof of uniqueness of the class.** A triangle-free graph with
independence at most three has order at most eight. On nine points
each degree would be at most three and also at least three, since
six nonneighbours give an independent triple. This contradicts
the degree sum. Thus in our 13-vertex cap-four output every degree
is four, by the same argument using nine nonneighbours. The exterior
degree sum leaves $24-14=10$ cross edges. The site degree sum leaves
$(28-10)/2=9$ site edges. Class 7 has vertices 1 and 2 with three
common neighbours $0,4,5$. The eight nonneighbours of 1 have
independence at most three and minimum degree at least two (otherwise
some vertex has six nonneighbours there). But 2 has degree at most
one there, impossible.

This example does **not** lift to the stated host. For instance the
row of $p$ would need to hit all nears missing 25 or missing 34.
Those nears are the six pairs of the cycle $0,4,3,1,2,5,0$.
A row has size at most three, so covering the cycle requires one
of its alternating triples $023,145$. Neither is independent in $J$.
Also every original link vertex would have at least five ambient
neighbours, exceeding $C$ since ambient neighbourhoods are safe.

### The two constructions in §3 have different reach

On the nine-label graph of [Seven §3](../../Private/Seven.md) use
$A=25,A'=46,D=125,D'=146$. There is no independent outside
transversal on either shore. Use the repeated-anchor construction
with $Y=01,V=37,R=18,S=46$. Its residual tops are $0126,1458,3458$
and its only residual near is $458$. Both last rows hit each of these,
are disjoint and avoid 25. This gives 16 vertices of cap five.
In contrast there is no choice of $X,Z,R$ for the second construction
of §3 in any of the four row orders. All nine classes admit solutions
if rows are free. These last comparisons are finite checks on a single
abstract exterior.

## 6. Reproduction and remaining question

At repository root run with Python 3.10 or later and assertions enabled.

~~~sh
set -e
cd RamseyRelative/Parallel/06-topology
python3 -B topology.py
python3 -B tests.py
~~~

[Checks.txt](Checks.txt) contains actual stdout in that order.
[topology.py](topology.py) checks the classification, all 20 choices
of optional edges obeying the frame conditions, the masks and Boundary.
[tests.py](tests.py) uses the two explicit exterior inputs of §5. It also
checks (1) symbolically by enumerating trace hits on the six rows
$p,2,3,4,5,T$ at each rank under the original occupation and shore
tests, including the specialisation to an empty row at $p$ and a copy
of row 2.
For each fixed labelled representative it branches through all independent
rows including the empty set, pruning by the site degree bound and
filtering later domains by each edge, nonedge and independent triple
as it becomes testable. Bit positions index rows or missed traces.
The counts are ordered assignments without quotienting by automorphisms.

The script checks all four successful six-label outputs and the first
output per class on nine labels directly for triangles, induced
exterior and absence of a $(C+1)$-set. It also recovers those rows
through the two-list test. In the restricted nine-label runs, outside
pairs are ordered, overlap is allowed, and the witness-template column
uses **all** domains of the class 8 construction in §3. It enumerates
$Z,R$ meeting tops jointly, then $X$ after the domain and near tests.
The counts do not sample the probabilistic host construction. Section 4
is a proof using the published bounds.

**Residual gap.** A counterexample to the two-rank assertion in the
question must realize the §2 obstruction on **both** signed exteriors,
hence both the §3 packing failures on all four orientations and the
simultaneous blockage of $p$-contacts on every missing pair. We have neither forced the disjoint
transversals in full generality nor built such a host. The §2 test
decides arbitrary rows for independence three. Failure there would
still leave site graphs of larger independence subject to all the
additional ranks in §1. No numerical endpoint is used or changed.
