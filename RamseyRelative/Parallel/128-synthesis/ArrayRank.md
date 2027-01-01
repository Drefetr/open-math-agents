# Two boundaries for the exact array rank

For a fixed exterior selection, all old endpoint choices and all selected
site subsets in [ArrayReturns](ArrayReturns.md) can be optimized together
using at most $(p+1)^2$ bipartite matchings. The rank test below is exact
for this installation. It retains conflicts at positions without a site.

A second result lets us choose **one matching before any sites are
installed**, for each exterior. All actual excesses on that exterior
must use paths of this matching. The example at the end shows why the
two tests are different.

## 1. One graph and one output for each installation

Take a four-clique-free $H$ at cap $C$ with $p$ disjoint eligible pairs
$x_i,y_i$, indexed in increasing order from 1. Eligibility means the
ends are nonadjacent with disjoint neighbourhoods, their combined
neighbourhood is triangle-free and contains no bare edge, and each
bare neighbour of either end is isolated there. Among all endpoints
$P$ the edges are exactly $x_i y_j$ for $i<j$, all marked.
A safe set avoids bare edges and triangles.

For any $B\subseteq[p]$ form $F_B$ by adding **every** diagonal
$x_i y_i$ even outside $B$, and an independent site $s_i$ for
$i\in B$ joined to $N_H(x_i)\cup N_H(y_i)$. No site sees both ends of
any diagonal. The diagonals are bare, the rows stay triangle-free and
all old bare edges stay bare. The output is four-clique-free. All site
choices are restrictions of one output, with unchanged conflicts on
the surviving points. Indeed any tip lost by deleting sites supported
an already marked old edge. A site contact can have only old tips.

## 2. Exact formula

Fix a safe exterior $R\subseteq V(H)-P$, always with witnesses in the
original host. Use $1\le a\le p+1$, $0\le b\le p$. Make a list
$$
 x_i\ (i\ge a),\qquad y_j\ (j\le b),\qquad
 s_h\ (h\in B,\ h\le a\text{ or }h\ge b).
$$
Discard points individually incompatible with $R$ in $F_B$.
On the remaining list $V$ put an edge between two points exactly if
they cannot both join $R$ in $F_B$. Write $K_B(R,a,b)$ for this graph.
Then with $\nu$ denoting matching number,
$$
 \boxed{\quad s(F_B)=
   \max_{R,a,b}\bigl(|R|+|V|-\nu(K_B(R,a,b))\bigr).\quad}          \tag{1}
$$

**Proof.** For an actual selection take $a$ to be the least selected
$x$ index and $b$ the greatest selected $y$ index, using $p+1,0$
respectively if absent. A site strictly between $a$ and $b$ would
make a triangle with $x_a,y_b$. Conversely the displayed list contains
no triangle. Its only possible type would be $x_i,s_h,y_j$ with
$i<h<j$, already excluded. This also proves that all surviving
conflicts after the individual tests are tested by pairs.

Moreover $K_B$ is bipartite. Place the $x$ points on the left and the
$y$ points on the right. A site with $h\le a$ sees no listed $x$ point,
so put it on the left. Every other listed site has $h\ge b$ and sees
no listed $y$ point, so put it on the right. There are no site-site
edges. Incompatibility between individually allowed points implies
adjacency. The bipartite cover theorem gives (1). The lists need not
actually attain the indicated boundary indices since each independent
choice is valid anyway.

### Paying for one common set of installed sites

For each $R,a,b$ let $K_0$ be the old part, $M_0$ any maximum matching
there, and
$$
          \sigma=C-|R|-|V(K_0)|+|M_0|\ge0.
$$
Write $U$ for the listed, individually allowed sites of $B$. At this
boundary we need at least $|U|-\sigma$ disjoint $M_0$-augmenting paths.
This is exact by (1) and symmetric difference with a maximum matching
of the enlarged graph. No such path can have only old endpoints since
sites are unmatched and cannot be internal, and $M_0$ was maximum
on old points. Equivalently find disjoint paths of two kinds, one
site to a free old point or two sites to each other, with
$$
       \#\{\text{unused sites in }U\}+
       \#\{\text{two-site paths}\}\le\sigma.                       \tag{2}
$$
At zero slack every listed site needs its own free old endpoint.
At positive slack a two-site path still costs one. The matchings and
paths may change with $R,a,b$. Only $B$ is common. Thus for
$|H|=L(C)-k$ every $|B|>k$ must fail (2) somewhere. The formula has
not eliminated the exterior quantifier.

## 3. Choosing a matching before the sites

For the same $R$ let $A$ be **all** endpoints individually compatible
with $R$ in $H$, without any boundary restriction. On $A$ put the
activated edges, those having a tip in $R$. Call this bipartite graph
$D_R$. Its independent sets can all join $R$ in $H$, since there
are no internal triangles or bare edges. Thus
$$
                d_R=(|R|+|A|-C)_+\le\nu(D_R).
$$
Choose **any** matching $M_R$ of size $d_R$. This choice may be made
independently for every $R$ before $B$ is known. Project $x_i y_j$
to $i\to j$. The projected graph consists of increasing paths and
isolates.

Suppose a safe selection of $F_B$ with exterior $R$ has size $C+q$,
$q>0$. Let $J\subseteq B$ index its selected sites and $O\subseteq A$
be its old endpoints. Let $e$ be the number of positions in $J$
with neither old end selected. Then
$$
                     |M_R[J]|\ge e+q,                             \tag{3}
$$
where brackets denote restriction to edges with both indices in $J$.
This holds even if the matching was chosen to minimize that left side.

**Proof.** Each endpoint at a selected site is individually admissible
with $R$ because the site covers its bare neighbours and link edges.
None of these endpoints can be matched to $O$. Indeed its opposite
matched point in $O$ and the activating tip would form a triangle
with the selected site. Also $O$ is independent in $D_R$.
Group $A$ into matched pairs and unmatched singletons. Each group
contributes at most one point to $O$. At most
$$
                 |A|-d_R-|O|\le |J|-q
$$
groups are empty. The $|J|+e$ missing endpoints at selected sites all
lie in empty groups. Each double count requires an edge of $M_R[J]$,
proving (3). In fact one can subtract the extra slack
$C-|R|-|A|+d_R$ from the empty-group bound.

As in ArrayReturns, at least $q$ projected paths of $M_R[J]$ have
nonempty positions at both ends. An internal position is empty by
the two matched incidences. A length-$l$ path uses at least $l-1$
empty positions and at least $l$ unless both ends are nonempty.
The nonempty ends select $y_i$ at the start and $x_j$ at the finish.

### A common recovery and a diversity obstruction

Take any family of exteriors containing all those that can occur in an
excess. For example retain all safe $R$ with $d_R>0$. Take the union
of the projected matchings on these exteriors. Any independent $B$
in that union gives a cap-preserving installation. At order $L(C)-k$
the union must have independence number at most $k$ for **every**
choice of the matchings. For $1\le k<p$ this requires at least
$p(p/k-1)/2$ distinct edges by the average-degree bound. If the
chosen matchings can be covered by $r$ path forests on the indices,
then $r\ge p(p/k-1)/(2(p-1))$. In particular one common path forest
always permits at least $\lceil p/2\rceil$ sites.

More sharply, every set $B$ of $k+1$ indices must have a single $R$
with $\nu(D_R-E[B])<d_R$, where $E[B]$ consists of all edges internal
to the index set. Otherwise choose matchings avoiding those edges for
all $R$. At $k=1$ every cell is therefore compulsory in **every**
maximum matching on some exterior, with $d_R=\nu(D_R)$ there.
Indeed an edge can be avoided by shortening a maximum matching by one.
This uses inactivity of all the other sites but keeps their old
endpoints available in the matching.

### Using reverse contacts only where a chosen matching needs them

Choose simultaneously a site set $B$ and a deletion $Y$ outside $P$.
For every exterior $R$ disjoint from $Y$ we may first apply (1) to
$F_B$ on that exterior. Skip it if already paid. On each remaining
exterior choose a matching of size $d_R$, independently. For every
nontrivial directed subpath on indices in $B$ of that matching, with
start $i$ and end $j$, require
$$
                N_H(y_i)\cap N_H(x_j)\subseteq Y.                  \tag{4}
$$
A matching with no such path needs no payment. Only paths in a
**single chosen matching** count. Do not take the transitive closure
after combining the matchings.

Under (4) the gain over $H$ is $|B|-|Y|$. In $F_B-Y$ add the union
of the requested reverse edges $y_i x_j$. They are bare. The old
endpoint graph remains bipartite, no site sees both ends of a reverse
edge and (4) removed every exterior tip. Thus any safe selection was
safe in $F_B$ before deletion and addition. An excess now requires
a nonempty-ended path of its own exterior matching by (3), but its
two selected ends are barred by the corresponding reverse edge.
This proves the gain. In a maximum-order comparison it cannot exceed
$k$. This version allows reselecting the matching after the common
deletion is known, without installing different graphs for different
exteriors.

## 4. Separation at growing matching demand

Let $p=2r$, $r\ge3$. Take the strictly forward graph on the endpoints
and one private tip $w_{ij}$ on each forward edge. Give $y_i$ for
$i\le r$ and $x_i$ for $i>r$ one private pendant each. Call these
$2r$ endpoints restricted. For every $i<j$ add a point $u_{ij}$ seeing
just $y_i,x_j$ and a private pendant $v_{ij}$. There are no further
edges. Each $u_{ij}$ sees two nonadjacent endpoints. These contacts
are bare. All pairs are eligible, since each combined neighbourhood
has the earlier-later bipartite graph with incident tip leaves, and
the extra bare neighbours are isolated there. Every forward and
reverse cell has its own witness. The deletion test of
[ReverseContacts](ReverseContacts.md) costs $\binom p2$ after the
diagonals are made available, by the disjoint length-one records
and the option to remove all forward tips.

Write $W$ for the number of forward tips, $U$ for the number of
$u$ points and $E=W+U+2r$. The original cap is $C=E+r$.
Each pendant pair costs one of its two points. The $r$ disjoint
triangles on $x_i,y_{r+i},w_{i,r+i}$ cost a further $r$ omissions
among the unrestricted ends and forward tips. Take all pendants,
all forward tips and the first $r$ points of the $x$ shore for equality.

**All $p$ sites can be installed.** In a safe selection one may
replace each selected $u$ by its pendant, and take every such pendant.
Let $m$ count missing pendants at restricted ends, $t$ missing forward
tips, and $J$ the selected sites. Then $|J|\le m$. The exterior
has size $E-m-t$, and $A$ consists of the $2r$ unrestricted ends and
$m$ released ends. Thus $d_R=(r-t)_+$. The surviving disjoint triangles
above supply a matching of this size, using only early-to-late edges.
If $J$ lies in a single half, (3) excludes excess.

Otherwise let $i=\min J\le r$ and $j=\max J>r$. A selected $y_h$ with
$h>i$ requires $w_{ih}$ absent by site $i$. A selected $x_h$ with
$h<j$ similarly requires $w_{hj}$ absent. The only possible duplicate
charge is $w_{ij}$, so these endpoints number at most $t+1$.
The remaining possible endpoints are restricted and number at most
$m-|J|+2$, since only positions $i,j$ among selected sites can
contribute one of them. Hence the size is at most
$$
                  E-m-t+|J|+(t+1)+(m-|J|+2)=E+3\le C .
$$

In contrast, with all $v$ points and forward tips and none of the
restricted-end pendants in $R$, every site is individually compatible
with $R$ and $d_R=r$. No chosen matching avoids the full installed
list. Thus the independent-set certificate of Section 3 can lose even
when the exact rank test wins. The construction tests a specific
installation below first-failure order. Other returns may also work.

[Checks](array_rank.py) compare (1) with direct ranks, check (3) on
actual excesses and test the separation. The unsolved issue is still
a global choice of more than $k$ sites or another reduction in a first
failure. These arguments are on paper.
