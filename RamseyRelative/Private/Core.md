# Rearranging the rows when neither original shore has an outside transversal

Work on a single exterior $J$ as in [Pivot](Pivot.md), of independence
number $b=C-1\ge3$. If its independence number is smaller, the empty
outside transversal already suffices there. Here a top is an independent
$b$-set, a near set is independent of size $b-1$, and a row is an
independent transversal of the tops. We allow arbitrary choices of rows.

**Theorem.** If $J$ is disconnected and has two disjoint rows,
there is a triangle-free graph of order $|J|+7$ at cap $b+1$
preserving $J$ as an induced subgraph. In particular failure of
the alternating-root repair forces **both signed exteriors to be
connected**. On either sign, the endpoints of any retained matching
edge give the disjoint rows.

The proof also gives local tests in a connected exterior. In the
second construction the three initial new vertices are independent.
This matters because §4 gives abstract data with *no* admissible
three-site path even after arbitrary reassignments of all rows.

## 1. Two local tests

Let $X,Z$ be disjoint rows of $J$. Suppose that $q\notin Z$
has distance at least three from $X$, allowing infinite distance.
All distances in the hypotheses are taken in $J$.
Add three vertices $x,y,z$ with rows
$$
      X\cup\{q\},\qquad X\cup N_J(q),\qquad Z.
$$
Each is independent. The first two jointly hit all near sets.
Indeed a near set missing $X$ and $N_J[q]$ could gain $q$ to
make a top missing $X$.

**Path test.** Suppose $q$ has no neighbour in $Z$ and some
$r\notin X$ has distance at least three from $q$. Put just the
edges $xz,yz$ on the three sites. This gives a triangle-free core
$T$ at cap $b$ by the joint near test. The vertices $q,r$ still
have distance at least three in $T$. The only new neighbour
of $q$ is $x$, and $r$ misses $x$. Therefore $N_T[q],N_T[r]$
are disjoint bipartite transversals of the independent $b$-sets,
by maximality. Use the
[four-cycle construction](../Folding/Critical.md#2-a-four-cycle-repair-and-rigidity-under-changing-one-vertex)
with parts the two singletons and their respective open
neighbourhoods. The resulting graph keeps every old edge and
nonedge of $T$.

More generally any triangle-free three-site core of cap $b$ in
a failure must have diameter at most two, and every edge must
be critical for the cap. For the latter assertion suppose
deleting an edge $uv$ leaves cap $b$. Its endpoints are then
at distance at least three, since a common neighbour would have
made a triangle. The two closed neighbourhoods in the deleted
graph still give disjoint bipartite transversals in the
**original** core. Their parts are singletons and open
neighbourhoods with the opposite endpoint excluded, so restoring
$uv$ spoils neither part. Every original independent $b$-set
is maximal in the deleted graph. Thus the four-cycle construction
works even if $uv$ lies inside $J$, with that edge retained.

**Independent-site test.** Instead suppose $X\cup Z$ hits every
near set and $Z$ has a strict independent extension in $J$.
Here $q$ may see $Z$. Leave the three sites independent. Every
pair of rows now hits all near sets. An independent $(b-2)$-set
missing all three could gain $q$ and would still miss $X\cup Z$.
Therefore the three-site core has cap $b$. A strict independent
extension of $Z$ gives a different legal row for $z$, so apply the
[two-completion construction](../DegreeThree/Transversals.md#1-the-residual-problem)
to the core minus $z$. This again gives $|J|+7$ vertices with the
required cap and induced exterior.

For example, in a failure, given any disjoint $X,Z$, every
$q$ at distance at least three from $X$ and at least two from $Z$
has all vertices outside $X$ within distance two. If $X\cup Z$
hits every near set and $Z$ is not maximal independent, every
vertex outside $Z$ is within distance two of $X$.

## 2. Proof of the disconnected case

The tops of a disjoint union are precisely the unions of local
maxima. Hence each row is a transversal of the local maxima in
at least one component, upon restriction. Otherwise disjoint
maxima could be chosen separately in every component. Restrict
each of the two given disjoint rows to one such component,
retaining only the resulting $X,Z$. They remain disjoint rows
of $J$.

If both are in one component, choose $q$ in any other component
and $r\in Z$. The path test applies. This also works when there
is a third component outside both selected ones. It remains to
treat two components, with a row in each. Now $X\cup Z$ hits
every near set because at least one component contributes a local
maximum. Since $b\ge3$, at least one component has more than one
vertex. Name its row $Z$. This component has an edge, so the
independent $Z$ omits a vertex $q$ there. The distance from $q$
to $X$ is infinite. Adjoining any member of $X$ gives a strict
independent extension of $Z$. The independent-site test applies.

## 3. A reason to retain the host data

For one directed endpoint $w$ let $R$ be its signed row and $D$
the row across its missing pair. For each top $I$ meeting $R$
only in $R\cap D$, keep the set $I-R$. Denote this family by
$\mathcal V_w$ and its minimum unrestricted hitting size by
$\tau(\mathcal V_w)$, infinite if an empty set occurs. Then
$$
                     |R|+\tau(\mathcal V_w)\le b-2 .
$$
In fact the [opposite witnesses](../Alternating/Split.md#3-where-the-two-signs-must-differ)
show that the opposite-colour exterior contacts at $w$ hit every
member of the family. A missed top could otherwise gain $v,w$
safely. Any triangle at $w$ needs one current-sign contact in
$R\cap D$ and an opposite contact outside $R$, since two common
neighbours of the pair are host-nonadjacent. There is no bare
contact at $w$ on such a top. The current row and the opposite
marked contacts are disjoint. Together with the root and two
link neighbours they have size at most $C$ since an ambient
neighbourhood is safe in a K₄-free graph. This proves the bound.
One can also include the eligible near sets of Split in the family.

## 4. A separation between the two three-site tests

Take a graph on the residues modulo 13 joining differences
$\pm1,\pm5$. Delete 0 to get $S$ and let $A=\{1,5,8,12\}$
be the former neighbours of 0. The following are small direct
checks in [core.py](core.py).

* $S$ is triangle-free of independence number four. Its only
  independent transversal of the 27 maxima is $A$.
* $\alpha(S-A)=3$. No two independent subsets of $S-A$
  jointly hit the maxima of $S$.
* The minimum unrestricted hitting size for all maxima of $S$
  is four. For the 12 maxima meeting $A$ just once, after their
  single point in $A$ is removed, it is three.

Take $J=S_1\sqcup S_2$ with corresponding $A_1,A_2$. Put
$b=8$ and use $A=D=A_1$, $A'=D'=A_2$ in Pivot notation.
Both shores hit the top and joint near lists, the retained
matching has disjoint rows, and $E=A_1\cup A_2$ is independent
and meets both families of troublesome near sets. These are
abstract exterior data.

No triangle-free cap-eight extension by three sites inducing
a path exists, even if all rows can be chosen afresh. The middle
row must be a top transversal and hence contains one $A_i$ by §2.
Both endpoint rows then avoid $A_i$. Their union must hit every
near set. In particular take any maximum in $S_i$ and a three-set
independent in the other copy outside its $A_j$. Both endpoint
rows contain $A_j$ and have no further points in that copy by
uniqueness of the independent transversal there. Hence their
restrictions to $S_i-A_i$ must jointly hit *all* maxima in $S_i$,
contradicting the second small check.

The independent-site test nevertheless gives an explicit graph
on 31 vertices at cap nine preserving $J$. Also, the displayed
rows do not lift to a capped signed host. At $w$ with row $A_1$,
combine each private maximum in the first copy with every maximum
in the second. The sets remaining after removing $A_1$ require
at least three hits, by the product argument of §2 applied to
the last small check. Section 3 permits only $8-2-4=2$ opposite
contacts. Thus this example separates two abstract constructions,
without showing that a three-site path can fail on actual
simultaneously obstructed terminal sides.

## 5. Controls

Run `python3 -B RamseyRelative/Private/core.py` from the repository
root with Python 3.10 or later. The script enumerates labelled
triangle-free exteriors of rank at least three on three through
six vertices. It constructs at most one output of each type per
exterior and checks triangle-freeness, independence cap and the
induced exterior directly. Every eligible disconnected exterior
admits a construction. The last two output columns can overlap.

| Order | Graphs | Disjoint rows | Disconnected with disjoint rows | Path outputs | Independent-site outputs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 1 | 1 | 1 | 1 |
| 4 | 23 | 23 | 19 | 19 | 19 |
| 5 | 376 | 346 | 151 | 211 | 121 |
| 6 | 5,789 | 4,477 | 1,906 | 2,836 | 2,956 |

For the product example the script enumerates all 144 independent
sets of one copy and all 1,521 ordered pairs from outside the row.
It constructs and checks the full 31-vertex output.
