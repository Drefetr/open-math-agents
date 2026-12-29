# Free direct rows and the deleted edge

**New consequence.** On one sign, suppose each shore has a bipartite
outside top transversal and neither has an independent one. If the
exterior is disconnected, the direct nine edges admit free rows on
that sign. Thus in the four-way blocked case a counterexample to free
repair must have **both exteriors connected**. The argument also applies
after restricting each sign separately to its lower traces. It does
not require a bound on contacts at the bare neighbour.

## 1. A construction with two centres in one row

Use the alternating boundary of [Split](../../Alternating/Split.md).
On one sign let $J$ be its triangle-free exterior on $P$, with
$\alpha(J)\le b=C-1$ and $C\ge4$. Tops, nears and lower traces
are all independent sets of sizes $b,b-1,b-2$. The four old rows
are independent top transversals, two per shore. The retained matching
connects disjoint rows, and a shore union hits every near. Outside
means outside the **original** union of the specified shore.

Use rows $X,Y,X',U,V,W,T$ at $x,y,z,u,v,w,t$, with edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Require independent rows disjoint along
edges. For each independent set of two, three or four sites their union
must meet every top, near or lower trace respectively. These conditions
are exact by maximizing the independent exterior completion. There
is no larger independent site set. A success keeps $J$ induced and gives
$|P|+7=N+1$ vertices at cap $C$.

**Lemma.** Write $N$ for the open neighbourhood in $J$. Let $B,B',D$
be independent top transversals, with $D$ disjoint from both $B,B'$.
Take $c\in B\cap B'$, $q\in B'-B$ with $N(q)\cap D=\varnothing$,
and $r$ outside $B\cup B'\cup D$ with $N(r)\cap B=\varnothing$.
Require $r$ to have distance at least three from each of $q,c$,
allowing infinite distance. There is **no distance restriction**
between $q,c$ beyond independence. Use
$$
\begin{array}{c|ccccccc}
 &X&Y&X'&U&V&W&T\\ \hline
 &\{q,r\}\cup(N(c)-N(q))&B&N(r)&B'&\varnothing&N(q)\cup\{r\}&D .
\end{array}
$$

Open neighbourhoods are independent. Deleting $N(q)$ from $N(c)$
makes it legal to put $q$ in $X$, and every deleted point remains in
$W$. The distances make $r$ legal in both rows. Since $c\in B$,
$N(c)$ misses $B$, and the other edge disjointness tests follow
from the hypotheses.

Every independent pair uses $B,B'$ or $D$, except $xz,xw,zw$,
which cover $N[r],N[q],N[r]$ respectively. Here $N[i]$ is closed.
A missing top could gain the centre. For the triples the following
table gives subsets of their row unions.

| Sites | Covered |
|---|---|
| $xzu,zuw$ | $N[r]\cup B'$ |
| $xzt$ | $N[r]\cup D$ |
| $yuw$ | $N[q]\cup B$ |
| $xzw$ | $N[q]\cup N[r]$ |
| $xuw$ | $N[q]\cup N[c]$ |

In the first three lines a missed near gains the centre off the
indicated transversal. In the final two it gains two independent
centres. The four-set $xzuw$ covers all three closed neighbourhoods,
so a missed lower trace gains $q,c,r$ together, again impossible.
This proves the lemma. The subtraction implements the shared-neighbour
correction of 14 and 16 while preserving the lower test.

## 2. Finishing the disconnected case of 14 §4

Tops exist by independent outside blockage, so $b=\alpha(J)$.
They are products of local maxima. A set hitting them all must hit
all maxima on some component, since otherwise local misses combine.
Say it supports that component. We recall two reductions from 14 §4
to make the dependencies explicit.

* If two disjoint independent top transversals $B,D$ can be localized
  leaving a component unused, take $f$ there and $s\in B$. The rows
  $$(D\cup\{f\}, B,N(f), B\cup N(f),\varnothing,
      \{f\}\cup(N(s)-D),D)$$
  pass. Indeed the only pairs without a transversal cover $N[f]$.
  Each triple covers $N[f]$ and a transversal off $f$.
  The four-set covers $N[f],N[s],D$ and gains both centres off $D$.
  The unused component and independence of $B,D$ give the triangle
  tests. Thus there are at most two components in a failure, using
  a retained pair. With two, neither component has two disjoint
  independent transversals of its maxima. Every old row supports
  exactly one component and its retained partner supports the other.
* Write $K_1,K_2$ for those components and $B,D$ for independent
  transversals of their respective maxima. If $K_1-B$ has a bipartite
  transversal $Q=Q_1\cup Q_2$ of the maxima of $K_1$, use
  $$(D\cup Q_1,B,D\cup Q_2,N(s),\varnothing,\{s\},D)$$
  with $s\in K_1-B$. Choose $s$ outside $Q$ if possible, otherwise
  adjacent to $B$ by connectivity. The triangle tests are immediate.
  Pairs pass by $D,B,N[s]$. Triples using $xz$ lose one unit in each
  component by $Q,D$. The others gain $s$ off $B$ or $D$.
  On $xzuw$, in addition to $D$ in $K_2$, the loss in $K_1$ is at
  least two. If $s\notin Q$, gain $s$ off $Q$. Otherwise only
  $B-N(s)$ remains, and $|B|<\alpha(K_1)$ since $Q$ misses $B$.
  Consequently if a shore's two rows support different components,
  localize its outside bipartite transversal to the component it
  supports, use that shore's supported row there as $B$ and the
  retained partner on the other component as $D$.

In a remaining failure both rows of one shore support $K_1$ and
both of the other support $K_2$. **The two restrictions on each
supported component must differ.** Indeed if the first two agree on
$K_1$, their common restriction is an independent top transversal
outside the opposite shore, since each opposite row misses its
retained partner. This contradicts blockage. The same argument on
$K_2$ also excludes a singleton component.

Now name the two restrictions on $K_1$ as $B,B'$ with
$q\in B'-B$. They intersect by the first reduction, so choose
$c\in B\cap B'$. Take a supported restriction $D$ on $K_2$.
That component is connected and nonsingleton, so its independent
$D$ omits some $r$. Every remaining condition of §1 follows from
separation into components. This proves the new consequence.

**Restriction to relevant labels.** Intersect all old rows with the
union of the lower traces on this sign and induce $J$ there. Every
point of every larger trace lies in a lower trace because $b-2\ge1$.
Hence the three lists are unchanged. Outside bipartite transversals
restrict, and an independent outside transversal on the restriction
would work on the original. Extend the new rows by taking no contacts
on omitted points. All tests still hold, proving connectedness is
necessary even on this restriction. As in 13 §4, vertices omitted
on one sign need not be omitted on the other.

## 3. Scope and proof checks for 13–16

* **05 §4 needs correction.** Independence of the three centres does
  not ensure that the neighbourhood of one can share a row with
  another. A length-two path already defeats that step. In $K_{5,4}$
  at $b=5$, take two singleton transversals in the larger part and
  its three remaining points as centres. The four independent sites
  $xzuw$ need three hits on the larger part and two on the smaller,
  impossible because no independent row hits both. This refutes the
  abstract implication with just 05 §4's hypotheses. The graph lacks
  the old shore near guarantee. The wheel host of 14 shows the row
  error on genuine data while admitting a repair. Discard the old
  clique and matching consequences as necessary conditions for
  failure. Pairwise distance at least three suffices, or use the
  corrected residual tests in 14 §3. The two-centre condition of
  16 §3 likewise needs the distance qualification in its revised text.
* **13 versus 16.** In 13 the fixed rows are $X=A,U=A',Y=D',T=D$
  and $V=\varnothing$ with $D\cap D'=\varnothing$. The demand on
  $X'\cup W$ is on all independent $b$-sets after adding $x,u$,
  with separate missing-pair near demands on $X',W$. Its host
  excludes every full exterior closed neighbourhood in that union,
  while a partial neighbourhood works. In 16 the fixed anchors are
  $X=A,X'=A'$ and $xv$ is deleted. Its closed neighbourhood sits
  in $U\cup W$, and the guaranteed completion at four or more
  orders only settles tests **avoiding** $v$. The remaining
  $yv,vt,xvt$ still demand a single compatible $V$. These claims
  have different hypotheses and conclusions.
* **15 versus 16.** With $xv$ absent and $T$ empty, $vt,xvt,zv$
  already force $V$ to hit all tops and all nears missing $A$,
  off $A'$, regardless of $Y$. The matching witnesses of 16 and
  the ordinary near lists of 15 defeat this step. In the two
  exceptional orders of 15 family II the first step succeeds.
  The universal conflict there for $U,W$ uses $Y$ empty as well,
  since $yu,yw$ then force both rows to hit the bulk top. Freeing
  $Y$ removes that inference. The minimum $|T|=1$ with $Y$ free
  in 16 is a statement on its family. No lower bound here defeats
  arbitrary $T$ on all eight orders.
* **Contact counts.** Under the four independent blockages, 14's
  finite profile classification gives free direct repair on both
  signs at 18 marked link-to-exterior incidences. At 19 it leaves
  at most one uncovered common point per chosen construction.
  A missed lower must contain that point and block $p$. The
  18-incidence argument of 16 fixes two old anchors and can leave
  a lower test even when every common point is covered, since the
  four rows of $xzuw$ then represent only one shore. A signed row
  of $p$ can be empty without its ambient contact set being empty.
  A trace missing the signed row permits insertion of $p$ by
  splitting.

The new proof is on paper. It uses no transfer of independent traces
across signs, no finite enumeration and no claim of formal verification.
The unrestricted direct problem on connected exteriors and the
fixed-anchor deletion problem with all five remaining rows free
are still open here.
