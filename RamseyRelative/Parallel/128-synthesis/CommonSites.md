# Each exterior loses one site, but no two sites work together

This is a barrier to rounding the [exact array rank](ArrayRank.md).
It includes arbitrary common deletions and uses graphs of arbitrarily
high prescribed connectivity and relative order approaching Ramsey
order. The controls fail an **exact** smaller-cap test. They are not
evidence against the comparison.

## 1. Statement

Use the strictly forward array and the full-row installation $F_B$ of
ArrayRank. The original graph is $H$ with safe rank $C$. A safe set
avoids bare edges and triangles. Indices run from 1 to $p$, $P$ denotes
the endpoints $x_i,y_i$, and all diagonals are installed. For any
$p\ge3$, deletion allowance $d\ge p$, connectivity target $l\ge1$ and
$\epsilon>0$ there is a four-clique-free $H$ with
$$
                (1-\epsilon)M(C)<|H|<M(C)
$$
and vertex connectivity at least $l$, where $M(c)=R(3,c+1)-1$.

* For **each fixed safe exterior** $R$ outside $P$, at most one pair
  of sites is forbidden. More precisely either every installation is
  safe at cap $C$ conditional on $R$, or the violating installations
  are exactly those containing one particular pair. Conditional means
  the old exterior part is exactly $R$.
* **Every pair** is forbidden by some exterior. For any $B$, even
  after deleting any $D\subseteq V(F_B)$ of size at most $d$, if two
  installed positions retain their sites and both old ends, then
  $s(F_B-D)\ge C+1$, with intrinsic witnesses after deletion.
  Thus the best net gain $|B|-|D|$ at cap $C$ is exactly one.
* For every installation containing two or more sites the rank before
  deletion is exactly $C+1$. The same control has the odd-walk and
  reverse-contact obstructions, as detailed below.

The gap is also exact for a natural fractional test. For each old
selection $T$ safe with all diagonals, let $J(T)$ be the sites
individually admissible with $T$. These sites can be taken together.
Use weights $0\le z_i\le1$ with
$$
             \sum_{i\in J(T)}z_i\le C-|T|.                          \tag{1}
$$
For every strictly forward array the constant $1/2$ is feasible.
Indeed an excess of $q$ using $J(T)$ needs $q$ vertex-disjoint
nonempty paths by [ArrayReturns, Section 3](ArrayReturns.md), hence
$2q\le |J(T)|$. In our controls each pair occurs with a common old
$(C-1)$-set. Summing $z_i+z_j\le1$ gives fractional optimum $p/2$
against integral optimum one. The fractional value refers to (1)
without deletions.

## 2. Choosing two active indices

First build a core with no deletion protection. Put in just the
forward edges $x_i y_j$ for $i<j$ among $P$.

**Supports.** For each $i<j$ give $x_i y_j$ its own tip $w_{ij}$.
For each of the two owners add a five-cycle through this tip and four
fresh vertices, joining the owner to every cycle vertex. Give each
fresh vertex a private pendant. Also give $y_i,x_j$ a common neighbour
$u_{ij}$ with its own pendant. Use no further edges in this part.
The $u$ contacts are bare. Let $f$ be the number of $w$ points plus
the number of pendant pairs in this part. At most $f$ points can be
taken there, and the $w$ points and all pendants attain it.

**Selectors.** Put $t=6\binom{p-1}{2}$. At each index make two
independent sides $A_i,B_i$ of size $t$ with all edges between them.
Half of $B_i$ sees $x_i$, the other half $y_i$. For each triple of
indices put six disjoint triangles across their $A$ sides, one vertex
in each, using fresh vertices for every triangle. This uses each $A$
point once. All selector edges except triangle sides are bare.

The old graph is four-clique-free. In the support part the exterior is
triangle-free and any two adjacent endpoints have just their private
tip in common. The selector triangles have no fourth common point.
Each pair is eligible. Its combined neighbourhood consists of the
earlier $x$ and later $y$ points joined completely, with incident tip
leaves and their attached cycles, and isolated bare neighbours.
In particular the full rows and diagonals obey ArrayRank.

For any safe selection in the installed graph let $I$ be the indices
where no $B_i$ point is selected, $m=|I|$. With $h$ positions outside
$I$ contributing an old endpoint or a site, the total selector count
is at most
$$
                  pt-6\binom m3-h t/2 .
$$
Indeed outside $I$ a selected $B$ point excludes the entire $A$ side.
The site sees all of its $B$ side by bare contacts, and a selected end
excludes half. Inside $I$ every indicated triangle costs an omission.
Sites preserve every old bare contact.

Put $E=f+pt$. The original rank is $C_*=E+3$. Outside $I$ the loss
exceeds the two possible ends per contributing position. Inside $I$
the bound $2m-6\binom m3$ is at most three except at $m=2$. In that
case taking all four ends loses the forward tip. Equality is attained
at any $i<j$ by taking the $A$ sides there, the $B$ sides elsewhere,
all $w$ points and all pendants, and $y_i,x_j$ with either $x_i$ or
$y_j$.

With sites there are still at most two selections per position by
bareness of the diagonal. Exceeding $C_*$ now requires $m=2$, $h=0$,
both sites in those two positions and full exterior count. Conversely
the same exterior with $y_i,x_j$ and both sites works. Neither selected
end is in either site row. All selected site contacts to $w$ points
are marked and no selected row edge occurs. This proves the exact
pair rule before protection.

## 3. Protecting both states of an exterior vertex

Here is a general substitution. Take $b$ with
$M(b)-M(b-1)>d+1$ and a triangle-free extremizer $F$ of order $M(b)$.
Such jumps exist by the elementary doubling argument in Section 5.
Remove a point $a$ to form $Q$. Deleting up to $d$ more points still
leaves an independent $b$-set. The independent set $N_F(a)$ hits all
independent $b$-sets in $Q$, or one could add $a$. Choose a minimal
such transversal inside it and split it into two nonempty parts
$L,R$. Each part alone can be avoided by a maximum. The split exists
by deletion robustness.

Use $m_0=2d+1$ independent terminals. For each pair of terminals use
a disjoint copy of $Q$ and join one terminal to $L$, the other to $R$.
The resulting graph is triangle-free. Put $g=\binom{m_0}2$ and
$h_0=gb$. A selection using $j$ terminals has size at most
$$
                         h_0+j-\binom j2 .
$$
Every pair of selected terminals loses at least one in its own copy.
After any $d$ deletions one can still attain $h_0$ with no terminal,
and $h_0+1$ with one. For the latter choose a surviving terminal
incident to no damaged copy. Each deletion excludes at most two
choices. Undamaged incident copies avoid the relevant part, and
other copies use robustness. The same overestimate of two excluded
choices covers terminal deletions.

Replace **each old exterior vertex** by one such graph. Its terminals
inherit all old adjacencies, using complete joins between terminals
when both vertices are replaced. Interiors have no outside contacts.
Keep the array endpoints unchanged. This preserves four-clique
exclusion and eligibility. Full installation commutes with the
substitution since sites see just terminals in place of exterior
neighbours. Edges internal to a replacement remain bare. Old triangles
and bare contacts lift on terminals with their original status.

If there are $s$ replaced vertices, projection onto vertices with at
least one terminal selected loses at most $s h_0$ points. The projection
is safe, and every safe selection lifts with exactly that bonus. Thus
both ranks increase by $s h_0$ and every excess of one still projects
to an excess of one, preserving the unique forbidden pair for a fixed
exterior. Write $H_0$ for the enlarged host and $c=C_*+s h_0$.

For the deletion assertion use two untouched installed positions
$i<j$. Lift their explicit excess from Section 2 using the protected
states. Each exterior group still has a surviving terminal even if
its state is off. We must check support loss when **other old endpoints**
were deleted. Selected selector edges lie in triangles whose third
group still exists. A selected contact from an endpoint or a site to
a $w$ terminal is still tipped by a fresh cycle vertex represented by
a surviving terminal, using the cycle for that same surviving owner
(or an owner of that site). No other selected edges require support.
This is why the private cycles were included. The selection remains
intrinsically safe and has size $c+1$.

The cycles also force the row obstruction before deletion. For a
forward cell omit $y_j$ at row $i$. A chosen terminal of $w_{ij}$
would have to be isolated, impossible on the odd owner cycle through
it by [ArrayReturns, Section 1](ArrayReturns.md). The other direction
fails likewise. Every cell has its own forward and reverse witnesses
so even one length-one record per cell in the reverse deletion test
costs $\binom p2$ points in total.

## 4. Why the protection costs order

A reusable compression explains the loss. In any core graph replace
one vertex by an independent terminal set with its original outside
neighbourhood, and attach an interior adjacent only inside this module.
Suppose internal conflicts are unchanged by the attachment, the module
has safe rank $h$ without using terminals and $h+1$ overall, and no
triangle mixes an interior and an outside vertex. The two extremal
states lift and project just as above. The module can therefore be
replaced by the single old vertex plus a disjoint triangle-free graph
of order $M(h)$ at the same cap. Here it is understood that the
core is four-clique-free and the terminal set is nonempty. A module
of size below $1+M(h)$ is impossible at maximum order.

In our case each module has size
$m_0+g(M(b)-1)\le gM(b)\le M(h_0)$ by disjoint union. In fact
$$
               |H_0|\le 2p+sM(h_0)<M(c)
$$
since $M(C_*)\ge2C_*>2p$. Protecting exterior states this way is
incompatible with the exact order requirement.

## 5. High connectivity and relative order

For completeness the separation can survive arbitrarily high prescribed
connectivity. We use
$$
                M(a+b)\ge M(a)+M(b)+\min(a,b)
$$
for positive $a,b$. Match $\min(a,b)$ pairs across two triangle-free
extremizers, using independent labels on each side. Add each matching
edge and a point seeing both old open neighbourhoods for its pair.
These points are independent. Matching edges stay bare and the graph
is triangle-free since no matched label is a neighbour of any matched
label on its own side. Replace each selected new point by a missing
end of its pair when returning to the original disjoint union. The
returns coexist by independence of the labels.

For fixed $D$ and $\eta>0$ there are arbitrarily large $t'$ with
$$
 M(t')-M(t'-1)>D,\qquad M(t'+c)<(1+\eta)M(t').
$$
Indeed $M(2a)\ge 2M(a)+a$ implies $M(t)/t\to\infty$ by iteration
on powers of two and monotonicity between them. Thus jumps are
unbounded. Each jump at $j$ is at most $j+1$, since deleting one
closed neighbourhood in a triangle-free extremizer costs at most
$j+1$ vertices and leaves independence number at most $j-1$.
Consequently $M(t+c)-M(t)\le c(t+c+1)=o(M(t))$ for fixed $c$.
This uses no asymptotic independence estimate.

A triangle-free extremizer $F'$ at such $t'$ is $l$-connected if
$D>l+M(l)$ and $t'$ is large. A separator of size less than $l$
giving two nonempty anticomplete parts with independence numbers
$a,b$ would have $\min(a,b)<l$ by the matching inequality above.
The smaller-rank part costs at most $M(l)$ vertices and the other
at most $M(t'-1)$, contradicting the jump.

Put $D>l+M(l)+l|H_0|+d$ and take $\eta<\epsilon$. Give every
vertex of $H_0$ its own $l$ distinct neighbours from one independent
set of $F'$, all choices disjoint, possible for large $t'$. These
bridges are bare. They add only isolated bare neighbours to the
combined rows, and those new points see no other core vertex.
Even after full installation the new row contacts are bare.
Removing fewer than $l$ vertices leaves the buffer connected and
each remaining core vertex joined to it.

All old rank upper bounds now increase by at most $t'$ by restriction.
They are attained by avoiding **all** attachment points in $F'$, even
after $d$ deletions, by the large jump. The joint exterior condition
persists since an excess must still project to a core excess.
The new cap is $C=t'+c$ and the order is $M(t')+|H_0|$, giving the
claimed relative bound. The same estimates show that removing the
whole core leaves cap $t'$ for cost $|H_0|<M(c)\le M(C)-M(t')$.
This is an affordable smaller-cap reduction at first-failure order.

Thus the example survives a large family of local tests and even a
relative order test. It cannot survive the exact deletion price on
its cut. It does not preclude other installations or give a first
failure. [Finite checks](common_sites.py) test the selector accounting,
protected states and simultaneous obstruction on small controls.
