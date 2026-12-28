# Both signs at a missing pair

**The two original seeds can cost arbitrarily many labels.** There are
actual signed hosts with a single common exterior contact per cross
pair, equal spoke colours there, and no independent outside transversal
in any of the four orientations. On **all eight directed missing pairs**
the seeds pass the top and near tests together. Each direction has just
one unpaid residual maximum. It is a lower trace containing both opposite
centres. Every way to pay it forces arbitrarily many omissions from the
seed union, even with free component flips and one deletion at an anchor.

The very same hosts admit the direct seven sites **without changing either
anchor**. The opposite centre pays the trace after replacing
$2k+2$ contacts of one seed, while at least $k$ omissions from
the two seeds together are unavoidable in the family indexed by $k$.
This separates the cost of retaining the seeds from the cost of retaining the anchors.

Sections 1–3 give general tests and a coupled positive result. In
particular, with singleton centres, disjoint same-shore rows and empty
`p` row, failure even after one deletion forces an odd path of length at
least three in the two private rows for at least one sign at **each**
link vertex. Sections 4–8 prove the example, including the opposite witnesses on the same
labels. Section 9 gives a finite control.

Base `Drefetr/open-math-agents`, `research/ramsey-relative-recurrence`,
`abf2f98c4966e44b27619648dad3607abbbc4330`. The refreshed tip and the
reference were identical. Work is confined to
`RamseyRelative/Parallel/04-signed/` on `research/rr-04-signed`.
The only existence lemma imported for the example is
[Separation](../../Components/Separation.md).

## 1. Exact tests, including a changed anchor

Use the [alternating boundary](../../Alternating/Split.md) in a
$K_4$-free host of safe cap $C=b+1$, with $m=b-2\ge1$. A safe set
has no ambient bare edge and no triangle. The original root $v_0$
has the bare neighbour $p$ and the marked four-cycle link with shores
$a,a'$ and $c,c'$. Remove these six vertices from the terminal set of
order $N$ to obtain $P$. In a chosen sign keep all ambient bare edges
and its own marked edges, writing $J$ for the induced exterior. The good
signing splits each surviving triangle, so independent sets in either
original side are safe. This inference will only be used before any changes.

For the directed missing pair $a\to c$, the missing edges are $ac,a'c'$
and the retained ones $ac',a'c$. Write $A,A',D,D',E$ for the original
exterior rows of $a,a',c,c',p$. Each link row hits all tops, the two
on either shore jointly hit all near sets, and $\alpha(J)\le b$.
Indeed insert $v_0$ and respectively one, two same-shore or zero
link vertices into a putative violating trace. Missing a row excludes
bare conflicts and any triangle there would be monochromatic.
Also $A\cap D'=A'\cap D=\varnothing$. Tops, near sets and lower
traces are independent in **this** $J$ of sizes $b,b-1,m$.

Use site order $x,y,z,u,v,w,t$ with rows $X,Y,X',U,V,W,T$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Rows must be independent and adjacent
rows disjoint. The cap is equivalent to
$$
 |I|+\alpha\left(J\left[P-\bigcup_{i\in I}\mathrm{row}(i)\right]\right)
 \le C
$$
for every independent site set $I$, since exactly those exterior
labels can be used with $I$. A site neighbourhood, consisting of its
row and its site neighbours, is independent. Hence
$|Y|\le C-3=m$, $|V|\le C-4=m-1$, and the nonedge $yv$ forces
$Y\cup V$ to hit **every** top of $J$. This support lies outside
$X\cup X'$ and has size at most $2m-1$.
Swapping $x,z$ is a site automorphism. It is distinct from changing
which missing pair supplies the seeds.

### Keeping the original seeds

Put $K_0=A\cup D$, $K=U\cup W$, and impose $A\subseteq U$,
$D\subseteq W$. Allow $X=A,X'=A'$ or erase one membership in one of
these two rows. Require the row and disjointness conditions above,
in particular $K\cap(V\cup T)=\varnothing$. Rebuild $L_X$ on
$(P-K_0)\cup\{a'\}$ using $J$ there and row $X'-K_0$ at $a'$.
The following list is exact.

| Family | Required test |
| --- | --- |
| All tops | Both $Y\cup V$ and $V\cup T$ hit |
| Tops missing the edited anchor, if edited | $T$ hits |
| Near sets missing $X\cup X'$ | Each of $U,W,T$ hits |
| Remaining near and lower tests | $\alpha(L_X-(K-K_0))\le m$ |

Indeed both seeds hit every top, and at least one anchor still does.
This accounts for all pairs except the first two lines. The triples
$xzu,xzw,xzt$ give the third line. The triples $xuw,zuw,yuw$ reduce
to hitting **all** near sets by $K$ since $X\subseteq K$. This is the
last line without $a'$. With $a'$ it requires hitting all lower traces
missing $K_0$ and $X'$ by $K$, exactly the $xzuw$ test. There are no
other independent triples or larger sets. The output preserves $J$
induced and has order $|P|+7=N+1$.

For unchanged anchors $L=L_X$ is the original induced graph in
[Rank](../../Components/Rank.md). Its rank is at most $b-1$, by the
top test at $A$ and the joint near test. The two middle lines are
vacuous. After an edit the last line is still a threshold test, with
no assumption that the old maximum list suffices. If the seed union
itself changes, use the site formula again.

## 2. Trimming contacts and extracting a failed trace

Work first with unchanged anchors. The residual family is the
independent $(b-1)$-sets of $L$, projected onto $P$. They are near
sets missing $K_0$, or lower traces missing $A,A',D$. Let $R$ consist
of the common exterior contacts of $a',c$ with both spokes opposite.
The set $(E\cup R)-K_0$ hits this family. A missed near set could
take $p,a,c$ in the original side. For a lower trace missing $E$,
insert $p,a,a',c$ in the host. This would give $C+1$ safe vertices
unless a triangle uses two inserted vertices. Indeed all relevant
spokes to the trace are opposite if present, and $p$ misses the link
by bareness of $v_0p$. Only the retained edge $a'c$ can make such
a triangle. This proves the hit in $R$. If the trace also misses
$D'$, use $p,a,c,c'$ as well to force the other opposite centre
on $ac'$.

Here is a precise way to trim this supply, or to test **all** payments.
It specializes the [joint flip system](../../Components/Flips.md).

1. Choose a bipartite top support $B\subseteq P-(A\cup A')$ for
   $Y,V$. Choose an independent $T$ outside $B\cup K_0$. In a
   successful solution one can discard $T\cap B$ from $T$, since
   it already lies in $V$ and only $V\cup T$ needs it.
2. Try subsets $M$ of $(E\cup R)-(K_0\cup T)$, or enlarge the pool
   to $P-(K_0\cup T)$ for the full seeded test. Set $K=K_0\cup M$.
   In $J[K]$ require a bipartition with $A$ pinned to $U$, $D$ to
   $W$. A double pin needs an isolate. On every nontrivial component
   the parity between any two pins must agree with their required
   colours.
3. In $J[B]$ pin $B\cap K$ to $Y$, and require every top missing
   $T$ to meet $V$. Test both flips of each free component jointly
   against those top clauses. Isolates can go to $V$ unless pinned.
   This enforces $V\cap K=\varnothing$. It also suffices if a solution
   originally duplicated an isolate, since $Y$ is used only via
   $Y\cup V$ once the seeds are present.
4. Require $M$ to meet the residual family. It suffices to try
   inclusion-minimal covers since removing supplementary points
   preserves feasible colourings and releases pins. Equivalently,
   after passing the colour tests use inclusion-maximal feasible $M$.

For the latter order, first check feasibility at $M=\varnothing$.
If that fails, there is an upper or colouring failure for this $B,T$.
Otherwise if no repair exists, each maximal feasible $M$ has a genuine
missed residual trace $I$. Each available point of $I$ separately
breaks a colour test when added, even allowing new flips. For a fixed
split, each point of $I$ in the pool is in $V$ or sees both $U$ and
$W$ in $J$. A point with a free colour off $V$ could simply be added.
For a minimal family of residual requirements with no feasible cover,
dropping any member gives a feasible support missing that member and
meeting all the others. Extend it maximally to get the same obstruction.
A restricted pool certifies failure only for that pool.

**A further opposite witness after trimming $E$.** If a residual
trace misses $R$ and the retained part of $E$, then it has a bare
$p$ contact among the omitted hits or contains an opposite edge
$ij$ in the host neighbourhood of $p$ with $i$ an omitted $E$ hit.
For a near trace insert $p,a,c$, for a lower trace insert $p,a,a',c$.
The preceding argument rules out every obstruction except one at $p$.
A triangle there needs an opposite exterior edge and at least one
chosen spoke. If the omitted $E$ hits are host-independent and
marked, $pj$ must be opposite too. The labels $j$ for fixed $i$
are host-independent by $K_4$-freeness at $pi$. They provide
alternative hits subject to the same colour tests. Such a trace
is lost on the other sign whenever the edge witness occurs. An
opposite centre alone leaves the trace's independence there open.

## 3. A paired repair and what blocks it

Assume from here through this section that **each cross pair has a
single common host contact in $P$, with equal spoke colours there**.
Assume also that the two same-shore rows on each shore are disjoint
on both signs. This is an extra hypothesis.
A contact at $c$ is called private here if it misses the opposite
shore in the host. No condition on its contact to $c'$ is implied.
Triangle splitting forces each centre to have the sign missing its pair. No centre sees
another link vertex, since that would impose the other colour at
one of its two contacts. Write
$$
 h=h_{ac},\qquad g=h_{a'c},\qquad
 B_c(h)=\{j\in P:cj,hj\text{ both opposite}\}.
$$

### Choosing the outside rows

Use $Y=D-\{h\}, V=B_c(h), T=D'$. The set $V$ is host-independent
as a common neighbourhood at the edge $ch$. It misses $D$, and
it lies outside both anchors by the common-contact hypothesis. A
top missing $Y$ meets $D$ only at $h$. Inserting $v_0,c$ forces a
triangle through $c$ since the sole chosen contact is marked. Thus
the top contains $h,j$ for some $j\in V$ and is lost on the other
sign. This proves the top tests for $Y,V,T$. We can also use $T=A'$.
The entire outside support lies in $(N_G(c)\cap P)-\{h\}$, of
size at most $m-1$. Indeed $N_G(c)$ is safe by $K_4$-freeness and
marking, and includes three boundary neighbours. If there is no
outside independent transversal, some such private top must occur
and there must be a $J$-edge between $Y$ and $V$. This last deduction
alone uses independent blockage in this test.

### Changing the partition of $K_0$

Retain the **union** $K_0$ but pin just $h$ in both rows. For
$K\supseteq K_0$ avoiding $V\cup T$, it suffices that $J[K]$ be
bipartite, $h$ isolated there and the residual family covered.
Duplicate $h$ and flip the other components freely. All tops
missing $Y$ contain $h$, so both $Y\cup U,Y\cup W$ hit. The full
union still hits all tops and all near sets, and the lower test
is unchanged. Retaining the separate seeds would additionally
require all the old pins of §2.

Suppose a trimmed $M\subseteq E-K_0$ covers all residual traces
meeting $E$, and $K_0\cup M$ passes the stated disjointness,
bipartiteness and isolation tests. If this does not already repair,
an actual residual lower trace missing $E$ contains $g$, and adding
just $g$ pays every outstanding trace. It misses $T=D'$ by the
singleton hypothesis. It belongs to $V$ exactly when $hg$ has
the opposite colour. If $hg$ is absent, the only remaining issue
is bipartiteness after adjoining $g$. An odd cycle must then use
$g$ and an odd path between two of its neighbours in $K_0\cup M$,
of length at least three by triangle-freeness. This also describes
how to use alternative trimmed hits from §2 if this choice fails.

### One deletion, with the tests rebuilt

Erase $h$ from $X=A$, take $X'=A'$, $Y=D$, $V=\varnothing$,
$T=D'$. Keep $K\supseteq K_0$ disjoint from $D'$, bipartite
with $h$ isolated and duplicated. Now $Y$ and $T$ each hit all
tops. The edited anchor affects the new triples with $x,z$.
Every near set missing $X,A'$ contains $h$, paying both $xzu,xzw$.
For $xzt$ require $D'$ to hit these near sets. A miss must meet
$E$ by inserting $a',c',p$ on the original side. Thus the extra
requirement is automatic for $E=\varnothing$. All other triples
use the full near test on $K$. The extra outside label $h$ is
already in $K$, so the lower test is exactly the old one. In
particular this deletion removes the conflict with $V$ even
when $hg$ is opposite. There is no assumption of safety of the
edited rows.

**Coupled consequence when $E$ is empty on both signs.** Fix $c$
and compare $a\to c$ with $a'\to c$ on the other sign. They
exchange $h,g$. The edge $hg$ if present is marked via $c$,
so at least one direction has no $hg$ in its own $J$. Choose such
a direction. Use $M=\varnothing$ and try $K_0$ then $K_0+\{g\}$.
The preceding deletion construction works unless **both** occur.

* There is a lower trace missing $A,A',D$, containing $g$.
* In $J[K_0-\{h\}]$ there is an odd path of length at least three
  between neighbours of $g$, one in $A-\{h\}$ and one in $D-\{h\}$.

In fact $J[K_0]$ is bipartite with $h$ isolated, so the second
condition is exact for the new odd cycle. At the $D$ endpoint
$f$ of that path the edges $cf,gf$ are marked via the triangle
$cgf$ and have the chosen sign. Thus $f$ belongs to the canonical
$B_c(g)$ on the other sign. It is a private contact at $c$ since
all cross contacts are singletons and $f\ne h,g$. This is a
transfer of incidences, without transferring independence. If
$hg$ is absent, the unchanged construction applies to **both**
directions with the same two possible obstructions.

Repeat for each of the four choices of $c$, allowing either shore
to supply it. Failure of the one-deletion test therefore requires
such a trace and path in at least four of the eight directions,
one ending at each link vertex. For example, if for some $c$
both signs' private row graphs are star forests, one of these
directions repairs with at most one deletion. This is a sufficient
theorem for the direct graph. It allows the old union to change
its partition, so it also explains why checking only the original
pins can lose a repair.

### Paying with $g$ after dropping selected contacts of $D$

There is a stronger coupled obstruction. Keep the empty-$E$
hypothesis on both signs and use a direction with $hg\notin J$.
If $hg$ is absent in the host use the unchanged anchors and
$Y=D-\{h\},V=B_c(h)$. Otherwise use the deletion above with
$Y=D,V=\varnothing$. Take $T=D'$ throughout. Put
$$
                 F=D\cap N_J(g).
$$
All of $F$ lies in $D-\{h\}$ and is host-independent by
$K_4$-freeness at $cg$. Each $f\in F$ has $cf,gf$ marked in
the chosen sign, so $F$ is **exactly** the opposite sign's
$B_c(g)$.

Choose an inclusion-minimal $F_0\subseteq F$ such that
$$
               K^*=(K_0-F_0)\cup\{g\}
$$
is bipartite in $J$. This is possible because removing all of
$F$ allows the two rows $A,(D-F)\cup\{g\}$. The label $h$ is
still isolated. Duplicate it and use any bipartition elsewhere.
In both versions $Y\cup V,V\cup T,K^*$ hit the tops. With
unchanged anchors, every top missing $Y$ contains $h$. In the
edited version $Y$ itself hits all tops. The $xz$ triples pass
as before. Since $X\subseteq A\subseteq K^*$ and $h\in K^*$,
the exact remaining test is
$$
   \alpha\bigl(L_A- (K^*-A)\bigr)\le m,\qquad
   L_A= \text{original side induced on }(P-A)\cup\{a'\}.
$$
Here and below only the exterior vertices of the named support
are subtracted. The larger graph $L_A$ restores **all** the
dropped labels to the test. The inequality excludes near sets
missing $K^*$ and lower traces missing $K^*,A'$.

**If this fails**, let $I$ be the exterior part of a violating
independent $(b-1)$-set. In the near case insert $p,a,c$,
and in the lower case insert $p,a,a',c$. The old obstructions
through $h,g$ are absent. The chosen $c$ contacts in $I$ are
all in $F_0$, so none is bare. All other inserted vertices
lack chosen contacts in $I$. The only possible violation is
therefore a triangle $cfj$ with
$$
 f\in I\cap F_0,\quad j\in I,\quad
 cf,gf\text{ chosen},\qquad cj,fj\text{ opposite}.
$$
Indeed $fj$ must be opposite and at least one spoke chosen,
and two members of $F$ cannot be adjacent. Also $gj$ is absent
by $K_4$-freeness at $cf$. Both $f,j$ are private at $c$
since $h,g$ are excluded from $I$ and there are no other shared
contacts there. On the opposite sign this gives an actual
edge from the canonical $V=B_c(g)$ to its $Y$ (the opposite
$c$ row minus $g$). Thus the missed trace itself disappears
on the other sign, while its edge constrains the other outside
support. If both directions at $c$ fail this test their two
witness edges must be distinct, as the required colours differ.

Moreover this very $f$ is an endpoint of the odd path obstruction.
Restoring it to $K^*$ creates an odd cycle by minimality. That
cycle must use both $f$ and $g$, since $K_0$ is bipartite. If
the edge $fg$ is a chord, use the odd one of the two smaller
cycles cut off by it. Removing $g$ leaves the required odd
path from $f$ to an $A$ neighbour of $g$, of length at least
three. All its other vertices survived the trimming.

Consequently, unless the direct repair succeeds, for **every**
such minimal trimming one finds this same combination of a
lost near or lower trace, a private opposite edge in that trace,
and an odd path through its specified endpoint. It suffices
for repair that some trimming have no such edge on those
traces. In particular one can test this without rank lists by
excluding all opposite edges from $F_0$ to private opposite
spokes at $c$. Choosing at least one direction per $c$ as above
gives the four simultaneous requirements. None of these arguments
uses an independent-set identification across signs.

## 4. An arbitrarily large loss even with free flips

**Theorem.** For every sufficiently large integer $k$, take
$b=k^{20}$ and $C=b+1$. There exists a host with the hypotheses
of §3, $E=\varnothing$ on both signs, and the following properties.

1. Each orientation has a bipartite outside transversal of size
   at most $m-1$ and no independent outside transversal.
2. On each directed missing pair the original seeds pass the
   triangle, top and near conditions together. In $L$ the only
   independent $(b-1)$-set is $\{a'\}\cup S_s$, where $S_s$ is
   the same lower trace for every direction of sign $s$.
   It contains both centres of sign $1-s$.
3. In any direct solution on sign $s$ with the original anchors
   or any erasures from them, the bipartite support $K=U\cup W$
   omits at least $k$ labels from the union of the original rows
   of **each** cross pair, and at least $4k$ from the union of
   all four rows. Thus even allowing a single omission from the
   seed union in addition to the anchor edit cannot suffice.
4. Every orientation admits a direct solution with unchanged
   anchors, retaining $U=A$ and replacing $2k+2$ contacts of $W$ by
   the single opposite centre $g$.

These are existence statements for actual signed graphs. No
minimality or criticality hypothesis is imposed. We give all
prescribed edges below and then apply the bare edge lemma. Take
the whole host as the terminal set.

## 5. Two classes that force the outside choices

Index each shore by $0,1$. Use $v_0p$ bare and colour the
root spokes by shore. Give cross edge $a_i c_j$ sign
$1-(i\oplus j)$. Create a single centre $h_{ij}$ adjacent to
both endpoints with both spokes of sign $i\oplus j$. Let $H_s$
denote the two centres of sign $s$, and $H=H_0\cup H_1$.
There are no other contacts to $v_0,p$. Each centre is shared
by the constructions below on the two shores. No other exterior
label sees two link vertices.

Make one class per shore. Within a class call its shore $a_0,a_1$
and the other $c_0,c_1$, transposing centre indices when reversing
shores. The centres stay **outside** the classes. Each class has
two units, one per $c_j$.

### A unit

For each $i=0,1$ put $h_i=h_{ij}$ locally, $s=i\oplus j$.
Make a pentagon on $h_i,u_i,d_i,e_i,w_i$ in that order, with
the last four labels fresh. Give its successive edges (including
the closing edge) and its spokes from $c_j$ the following colours.

| | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| Pentagon edges | $1-s$ | $s$ | $1-s$ | $s$ | $1-s$ |
| Spokes | $s$ | $1-s$ | $s$ | $s$ | $1-s$ |

The spoke to $h_i$ is already present. The lowercase pentagon
labels here have no relation to the new sites.

Select the allowed pairs using the following sequence. Start
with $h_0$ active. Use one toggle per step and put one idle
step between consecutive toggles, giving 35 steps.

~~~text
+u0 -u0 +w0 -w0 -h0 +d0 +e0 -e0 -d0
+d1 +e1 -e1 -d1 +h1 +u1 -u1 +w1 -w1
~~~

At step $i$ make two sets $L_i,R_i$ of 12 fresh vertices each.
Attach $L_i$ to $a_0$ and $R_i$ to $a_1$. Join $L_i$ completely
to $R_i$ and also to $R_{i+1}$ when that step exists. A label
activated at $i$ sees all of $L_i$, and one deactivated there
sees all of $R_i$. These edges and the control attachments are
bare. Put $\ell=35\cdot12=420$. Finish the shore class with
$b-2\ell-4$ independent fillers attached by bare edges as evenly
as possible to $a_0,a_1$, one attachment per filler.

### Capacity of a unit and its available pairs

Count its two centres along with the unit. A safe choice takes
at most 12 controls per step. If a step is empty, even taking
all ten pentagon labels gives at most $\ell-12+10$. Otherwise
the occupied sides are a prefix of right sides followed by a
suffix of left sides. The forbidden transition is $L_i,R_{i+1}$.
A label can be selected only if active at this cut. At most two
are active, and every active pair is one of
$$
  \{h_i,u_i\},\qquad\{h_i,w_i\},\qquad\{d_i,e_i\}.
$$
Each occurs, and every one forms a triangle with $c_j$. Thus
the capacity is $\ell+2$, dropping by at least one when $c_j$
is selected. At capacity on sign $s$ only the three pairs with
$i\oplus j=s$ work, since their pentagon edge is opposite.
All three work with the full controls of the corresponding cut.

With one shore class and $H$, each centre has been counted
exactly once over its two units. The exterior capacity is $b$,
losing at least one per missing filler and one per selected
$c_j$. Each selected $a_i$ costs its own distinct missing
filler. At most one of $v_0,p$ can be used. This proves the safe
cap for sets confined to this class, $H$ and the boundary.

## 6. Lower traces and paths forcing omissions

For each sign $s$ make a class $F_s$ of $b-4$ independent
fillers with no link contact. Join each of the two centres of
$H_s$ by bare edges to ten fillers of $F_s$, using disjoint
tens. Set
$$
                         S_s=F_s\cup H_{1-s}.
$$
This set is independent even in the host and has size $m$.
It misses all four link rows in sign $s$. In sign $1-s$ the
same labels still form an independent set but each of the
four rows now hits it through a centre.

Add a fifth class of path vertices. For each sign $s$, partition
$F_s$ into groups of size $k^2$ with a possible smaller last
group. Also use each centre of $H_{1-s}$ as its own singleton
group. For every such group $Q$ and every one of the four
cross pairs $a,c$, create $k$ paths
$$
                             z_1 z_2 z_3 z_4
$$
on fresh vertices, disjoint over **all** choices. Attach them
respectively to $a,c,a,c$. Join each $q\in Q$ to both $z_1,z_4$
of every one of these $k$ paths. Make all these edges bare with
one exception. For a singleton centre $q$ and an end $z$ whose
link attachment $w$ sees $q$, give **both** $qz,wz$ sign $s$.
The spoke $wq$ has sign $1-s$.

For every $q\in S_s$ and each cross pair, the path vertices
therefore belong to the union of that pair's two sign-$s$ rows.
They form $k$ five-cycles through $q$ in $J_s$, disjoint away
from $q$. Any bipartite induced support containing $q$ must
omit at least one label of each path, independently of any
prescribed colours. This also gives the $4k$ bound by summing
over the four pairs at the **same** $q$.

### Checking all prescribed triangles

There are no edges other than those specified so far, before §7.
The triangles are precisely the following.

* The root and centre triangles at the link.
* The triangles on pentagon edges with their $c_j$.
* The exceptional end triangles $qwz$ of the fifth class.

For the controls, adjacent groups attach to different link
vertices. A label's two toggles, if both present, are separated
by at least one idle step, so it never sees adjacent controls.
A control sees at most one toggled label. The only centre toggles
are deactivation of $h_0$ on a right group and activation of
$h_1$ on a left group. Both attach to the other anchor. Thus
no control creates a triangle. Pentagons from different units
can share only a centre, with no edges between their private
vertices. In the fifth class consecutive path vertices see
different link vertices, the ends are nonadjacent and each
group is host-independent. The filler edges to excluded centres
cannot close a triangle since those centres are in other groups
and no path end sees both. This proves the list.

Each listed triangle splits. There is no fourth common neighbour
of a root or centre triangle, since exterior contacts across a
pair are unique and centres miss the root. For a pentagon triangle
a fourth neighbour would have to see consecutive pentagon points
as well as $c_j$. The list and the chordless pentagon preclude
this. At an exceptional end the only other neighbours are path
neighbours missing its link attachment. This verifies $K_4$-freeness
and the ambient marking claimed above.

## 7. Separating the classes and proving the cap

Apply [Separation](../../Components/Separation.md) with its
$h=k$, $n=b$, $P_*=P-H$ and the five indicated classes. Allow
all cross-class nonedges without any common neighbour in the
prescribed host. In the first four classes use the fillers
as $D_i$ and every vertex of $P_*$ outside that class as $E_i$,
including the path vertices. For the fifth use $D_i=E_i=\varnothing$.

Here are the hypotheses in detail.

* The four large classes each have $b+O(1)$ labels, and the
  fifth has $O(k(b/k^2+1))=O(b/k)$. On $P_*$ the prescribed
  graph has $O(bk)$ edges and maximum degree $O(k^2)$.
  Each lower filler touches $8k$ path ends and each path end
  touches at most $k^2$ labels of its group.
* Per vertex at most $O(k^4)$ partners are excluded by distance
  one or two within $P_*$. Common neighbours in $H$ cost $O(k)$
  more, since a centre has only $O(k)$ contacts. The root and
  $p$ have no exterior contacts.
* Each link vertex has all but $O(b/k+1)$ of its exterior
  contacts in the single class of its own shore. Hence pairs
  across disjoint collections of classes forbidden via link
  vertices total $O(b^2/k+b)$. Together the exclusions are
  $o(b^2)$, leaving at least half of the pairs between any
  two threshold sets of the lemma.
* Individually each vertex of $P_*$ sees at most one link vertex.
  Such a common neighbour rules out at most half of a large
  class's fillers up to rounding. Thus at least $b/3$ eligible
  partners remain in each required list for large $k$.

Fix the added bare edges supplied by the lemma. They have
maximum degree $O(k^3)$ and create no triangles. No new edge
touches $H$ or joins two labels in one class.

Let $I$ be the exterior part of any safe set. If $|I|<b-4$,
even the whole boundary fits at cap $b+1$. Otherwise
$I-H$ has size at least $b-8$. By the lemma all but fewer
than $\lceil b/1000\rceil$ of these points are in one class,
necessarily a large one. Write $j$ for the number outside this
class in $I-H$. They forbid at least $10j$ distinct fillers
of that class. With a shore class dominant, §5 gives
$|I|\le b-10j+j$, counting all centres in its units. With
$F_s$ dominant the coarse bound is
$(b-4)-10j+4+j=b-9j$. Both force $j=0$.

The shore case is now proved by §5. In the $F_s$ case a centre
of $H_s$ would lose ten fillers, impossible in this range. If
$t$ of the remaining two centres occur then $|I|\le b-4+t$.
They prohibit taking both ends of $t$ disjoint link pairs
by triangles. Thus at most $4-t$ link vertices and one of
$v_0,p$ can occur. The total is at most $b+1$. Equality is
attained by a full shore choice in either sign and the original
root. In particular the safe cap is exact, and the full shore
choices give actual tops.

The proof gives the classification used below. Any independent
exterior trace of size $b-d$, $0\le d\le2$, comes from one shore
class with all but at most $d$ of its fillers, or has $d=2$ and
is exactly $S_0$ or $S_1$. In the second case equality in
$b-4+t$ requires both permitted centres and all the fillers.
This classification uses safety only on the original sides.

## 8. Verifying the separation of the two repair problems

**Outside transversals.** Fix sign $s$ and anchor the shore of
one class. In each of its two units use the three available pairs
of sign $s$ from §5 and their full control cuts. Together with
the fillers these give all nine combinations as tops. The added
edges cannot change them. The outside projections are all unions
of one choice per unit from
$$
                     \{u_i\},\quad\{w_i\},\quad\{d_i,e_i\},
                       \qquad i=s\oplus j.
$$
Indeed all controls, fillers and selected centres are in the
anchor union, and the private pentagon vertices are outside.
To hit every product an outside set must meet all three choices
in at least one unit. An independent set cannot do this, since
$u_i d_i$ and $w_i e_i$ are edges in sign $s$. Both signs and
both shores are covered. Section 3 supplies a bipartite outside
transversal in each case.

**The residual maximum.** Fix any directed missing pair $a\to c$
in sign $s$. Same-shore rows are disjoint, as each exterior label
sees at most one link vertex per shore. Use
$$
           X=A,\quad X'=A',\quad Y=D-\{h\},\quad
           V=B_c(h),\quad T=A',\quad U=A,\quad W=D.
$$
The top and triangle conditions hold by §3. Every near trace
meets $K_0$ through the fillers of $a$ or $c$ in its dominant
class. A lower trace in a shore class does too. Of the two
remaining lower traces $S_{1-s}$ contains $h$ and $S_s$ misses
all four rows. Hence $\{a'\}\cup S_s$ is the **unique** residual
maximum. Its opposite hit $g$ is outside $V\cup T$ since the
centres are pairwise nonadjacent. The obstruction here persists
after all forbidden-row and colour choices are relaxed except
bipartiteness of $K$.

Indeed even after erasing anchor memberships, $S_s$ misses
$X\cup X'$. The independent four sites $xzuw$ force
$K\cap S_s\ne\varnothing$. Use any point of that intersection
in the cycles of §6. This proves both omission bounds. In
particular changing the sign, shore, direction, anchor order,
paid point or flips cannot save the seeded approach. The two
signs use different missed traces, each paid automatically by
the other sign's seeds on exactly the same labels.

**The opposite centre itself pays after trimming one seed.**
Keep the displayed rows except for
$$
                    W=(D-N_{J_s}(g))\cup\{g\}.
$$
Exactly $2k+2$ labels are removed from $D$. Indeed the removed
labels are precisely the exterior common neighbours of $c,g$
whose two incident edges have sign $s$. The triangle list in
§6 supplies the two pentagon neighbours at $c$ and one end
from each of the $k$ paths for each of the two cross pairs
incident with $c$, using the singleton group of $g$. All
these labels have the required colours. No other triangle on
$cg$ uses an exterior point, even after separation. Thus the
cost is exactly the size of the other sign's $B_c(g)$.

In particular no ordinary shore filler is removed and $h$
stays in $W$. The row is independent, and $g$ avoids $T,V$.
All tops missing $Y$ still meet both $U,W$ through $h$.
All tops meet $U$, and the other top clauses are unchanged.
Every near or lower trace from a shore class still meets $K$
through the fillers, since at most two of them are missing.
Finally $S_s$ meets $W$ at $g$ and $S_{1-s}$ meets $U$ at $h$.
This checks all ranks after losing a seed. The construction
retains both original anchors and every membership of the first
seed in **all eight** directions. The $2k+2$ count is for this
repair, with no claim that it minimizes the loss.

## 9. Finite control and remaining question

Run with Python 3.10+ and assertions enabled at repository root.

~~~sh
python3 -B RamseyRelative/Parallel/04-signed/check.py
~~~

[check.py](check.py) uses $b=2048$, three copies and group
size 128 as independent small inputs for the **prescribed** graph.
It reconstructs ambient marking, checks common neighbourhoods
for $K_4$, checks all triangle colours and the four singleton
contacts, and enumerates the control cuts. It checks projected
tops, private opposite edges, both lower sets, path memberships
and the site formula on the displayed sets before and after
trimming. It compares the removed contacts with the other sign's
$V$ directly. It runs both the unchanged rows and the deletion
of $h$ with $Y=D$, empty $V$ and $T=D'$. The occupation check
takes the largest subset of
each displayed set avoiding the occupied rows. Cycle checks count
directions, including the same path in the reversed direction
when applicable. The check counts the contacts removed in each
opposite-centre payment. The actual output under Python 3.12.16 was

~~~text
prescribed vertices=11626 edges=147737 triangles=96
selector units=4 full cuts=144 length=420
projections=36 candidate subsets=1024 independent covers=0
directed pairs=8 private top incidences=192 cycle checks=49104
opposite-centre payments=8 contacts removed per payment=8
site sets=27 occupation checks on displayed sets=63936
~~~

This finite check does not add separating edges or certify a cap
for the small skeleton. The existence, cap, classification and
omission bounds above are paper proofs.

**Remaining gap.** No fixed bound on omissions from the original
seed union suffices, even under the singleton hypotheses.
It remains open whether at most one anchor deletion always suffices
under the four bipartite hypotheses when the other five rows
are free. In §3 the odd paths obstruct a particular payment with
the old union. Section 8 shows why such paths alone cannot
rule out a direct repair.
