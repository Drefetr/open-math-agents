# A paired Ramsey graph on groups of split pivots

The exterior itself need not prevent simultaneous blocking in
[AdaptiveSplits](AdaptiveSplits.md). We can impose the bound on
the sites, even when **either** copy of each pivot can block
a return. The Ramsey graph needs only two vertices per reserve,
regardless of how many pivots it controls. A perfect matching
costs no extra Ramsey order.

## 1. A cut test at arbitrary cap

In a four-clique-free graph $G$ of safe cap $C$ take disjoint
independent sets $A,P$ with $|A|=r\ge1$, and partition the rest
into $Y,W$. Safety excludes triangles and bare edges (edges
without a tip). Assume the following.

* No originally bare edge joins $A$ to $P$ or $A\cup P$ to $W$.
* An edge in $W$ with a tip in $A$ has no tip in $W$.
* Split each $p\in P$ into adjacent sites with disjoint
  independent rows in $W$. For every edge in $W$ tipped by
  $p$ and supported also in $W$, its ends must occur in
  opposite rows of that pair.
* Partition $P$ into groups $P_a$ indexed by $a\in A$.
  If $apx$ is an original triangle with $x\in W$, require
  $p\in P_a$.

For clarity, the third condition just requires bipartiteness
on the induced graph on the required endpoints in each link.
The hypotheses can always be tested after further payments in
$W$. For example, starting at **any** independent $A$ one
can choose independent pivots from the vertices adjacent by
a marked edge to exactly one member of $A$ and by no bare
edge to $A$. Pay all bare neighbours outside these sets and
then hit the triples consisting of an edge topped by $A$
and a surviving exterior tip. At each pivot hit odd cycles
on the remaining required endpoints. Take the union as $Y$.
Deleting more points only relaxes these tests. This is one
way to construct a cut, with no assertion about its cost.

Put
$$
 b=\min\{j:M(j)\ge 2r\},\qquad d=r-b,\qquad
 k=|Y|+r-|P|,
$$
where $M(j)$ is maximum triangle-free order at independence
number at most $j$. We have $b\le r$ by disjoint edges.

**Theorem.** There is a graph of safe cap at most $C-d$ and
order $|G|-k-z$, with the common deletion price $z$ below.
In particular in a maximum-order first failure of order
$n=L(C)>M(C)$ at the least failing cap, for $d>0$ we must have
$$
                  k+z\ge n-M(C-d).                               \tag{1}
$$
At any order the net gain at cap $C$ by disjoint Ramsey
recovery is at least $M(d)-k-z$.

## 2. Matching at exact Ramsey order

There is a triangle-free graph $Q$ on $2r$ vertices with a
perfect matching and $\alpha(Q)=b$. Take a triangle-free
extremizer of order $M(b)$. After any $s$ vertices are removed,
if there are $q\ge2$ components with independence numbers $a_i$,
then
$$
      M(b)\le s+\sum_i M(a_i)\le s+M(b)-q+1 .
$$
Here $\sum_i a_i\le b$ and the positive-cap merge of
[AdjacentClasses §1](AdjacentClasses.md) gives the second bound.
Thus there are at most $s+1$ odd components, also when $q\le1$.
By the Tutte–Berge formula there is a matching missing at
most one vertex. Induce on $r$ matched pairs. Minimality of
$b$ gives equality in the independence bound. This argument
concerns a triangle-free extremizer, with no tie assumptions
on its marks or any equality of extremizers.

## 3. Installation and the physical bill

Assign one matched edge of $Q$ to each group and send the two
sites of each pivot bijectively to its two positions. The flips
can vary even within a group. Between **different** groups add
all site edges whose images are adjacent. Inside groups keep
just the original pair edges. For every new cross edge $uv$
and every $x$ in the intersection of its rows record $\{u,v,x\}$.
Pay any vertex cover of these triples by deleting physical sites
or exterior vertices. Its size is $z$.

Every site edge is bare. Indeed the site graph maps to $Q$,
and the common exterior tips are absent. Independence of each
row rules out every other triangle at a site. The exterior
therefore has no new support and the graph is four-clique-free.

Take any safe selection. Project selected sites to pivots,
one per selected site. The projection with the selected exterior
is originally safe by the opposite-row condition. In particular
an edge lacking exterior support could not have been selected.
Choose one selected site per represented group. Their images
are independent in $Q$ because all cross edges were installed
on surviving sites. Thus **at most $b$ groups are represented**,
even if both bits occur in a group. Append every reserve of an
unrepresented group. Its only possible triangle blocker would
need a selected pivot of that group, by the first two conditions
and independence of $A$. This proves the theorem.

### A price before assigning the template

For $r>1$ put $\pi=(e(Q)-r)/(2r(r-1))$. Assign matched pairs
uniformly without replacement and flip each pivot independently.
Every fixed pair of sites in different groups becomes adjacent
with probability $\pi$. For a physical exterior vertex $x$ let
$m_x$ count unordered pairs of sites of different groups whose
rows both contain it. Then some installation has
$$
 z\le\left\lfloor\sum_{x\in W}\min(1,\pi m_x)\right\rfloor,
 \qquad \pi\le (b-1)/(2(r-1)).                                   \tag{2}
$$
Delete $x$ once if any such pair becomes adjacent and use the
union bound. The degree estimate follows from triangle-free
neighbourhoods being independent. One can prepay any set of
sites before evaluating (2), counting them once and omitting
their rows. In particular (1) applies to the resulting bound
for **every** such prepayment. This tests one common graph
before seeing any selection.

## 4. Exactness of the group bound and a separation

Take $r$ reserves $a_i$, and $m\ge1$ private pivots $p_{ij}$
per reserve. For each pivot make a private path $x,u,v,y$
of length three. Give this path two nonadjacent tips, its
pivot and a private exterior vertex $w$. Join $a_i$ to
$p_{ij},x,y$ in every one of its blocks. Finally add $m+2$
deletion points per index $i$, each seeing the pivots of
group $i$ and the reserves other than $a_i$. These points
form $Y$. There are no more edges.

The last neighbourhoods are independent. At a pivot the
path together with its reserve gives a pentagon, and no
four-clique occurs. After opening $A,P,Y$ the whole path is
mandatory since $w$ survives. Thus its two ends are in
opposite rows. All rows in different blocks are disjoint,
so $z=0$. Every reserve can be blocked using **either** site
of any of its pivots, by taking the path endpoint in the other
row. Such choices coexist across arbitrary distinct blocks
whenever the chosen sites are independent. Without extra
wiring even all reserves can be blocked together.

More generally keep these rows and pair edges, and allow any
additional bare site edges without deletions. Restrict to one
prescribed pivot per group. Those $2r$ sites are triangle-free
and hence contain an independent set of size $b$, using distinct
groups. The corresponding opposite endpoints witness $b$
simultaneous blocked reserves. Thus the theorem attains the
least possible worst-case number of blocked reserves in this
model. Wiring just one designated site per pivot leaves all
reserves simultaneously blockable by the undesignated sites.
This is an exact statement about unchanged projection and
return availability, not about the actual cap of every wiring.

Here $k=3r$ independent of $m$. The guaranteed order gain
$M(r-b)-3r$ divided by $r$ tends to infinity since
$M(j)/j\to\infty$ by [ReturnSlots §2](ReturnSlots.md) and
disjoint repetition, so $b=o(r)$. One can even choose
$m\ge M(r)$, making deletion of all pivots with the same
opening unaffordable by disjoint credit alone. The graph is
a control below extremality. We do not know that every first
failure admits a grouping with sufficiently small total cost.

[Checks](paired_groups.py) test both orientations, the physical
projections, the matching extraction and the common deletion bill.
