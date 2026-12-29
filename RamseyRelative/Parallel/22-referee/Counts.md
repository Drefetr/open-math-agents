# Outer construction, sampling and safe sets

Use [Host §§3–7](../12-synthesis/Host.md) and
[Hybrid §§1–3](../12-synthesis/Hybrid.md) as the prescriptions.
This is a derivation of their estimates. Bulk subscripts $+,-$ are
class names, independent of sign. A unit is an ordinary bulk point,
a **whole** leaf block's $w=k+1$ singleton leaves, or one target
filler. A trace misses a unit when it misses every label of the unit.

## 1. Deterministic costs and witnesses

Fix $k$ and the finite device of [Grid](Grid.md) once. Set
$n_0=h^{20}, s=h^4, t=h^{18}$ and let $Q$ be a bare path of order
$2s$. Its $q_P=\binom{2s}{2}-(2s-1)$ nonedges use distinct vertices.
On each shore use the same three block budgets of Grid §4.

| Block | Slots $l$ | Labels $p_0$ | Budget |
|---|---:|---:|---|
| All $2k+2$ cores together | $32(2k+2)$ | $40(2k+2)$ | $M_c$ |
| One path nonedge | $w$ | $2w$ | $M_p$ |
| One leaf block | $w$ | $w$ | $M$ |

The constants can be very large. The interval $[n_0,n_0+M)$ contains
exactly one integer of the residue $1+M_c+q_P M_p-s\bmod M$.
Put $b=n+s$, $C=b+1$, $m=b-2$ and $D=(b-1-M_c-q_PM_p)/M$.
Then $D\sim n_0/M$ since $q_P=O(h^8)$. Thus for all large integer
$h$ both alternating leaf types occur $\Theta_k(n_0)$ times.
A link vertex has $M$ contacts in each leaf block of its type,
$M-w$ in each other block. Including paths, cores, targets and
live attachments, its degree is $(1-w/(2M))n_0+o_k(n_0)$.
This use of $o_k$ fixes $k$ before increasing $h$.

**Boundary and cores.** The link is $K_{2,2}$ with index colours
$1\oplus i\oplus j$ and opposite constant spoke colours. The only
other root contact is the bare edge to $p$. In the base examples
$p$ has no other contacts. For [the 40-point copy](../../Bipartite/Example.md)
the eight matched pairs and 24 guards give at most 32. In a full
copy index slots by $h_{0ij}$. Choosing state zero forces zero at
$(1-i,\bar l)$ whenever $\max(j,l)\ge2$, by the guard on
$h_{0ij},h_{1il}$. Here the bar exchanges columns 0 and 1 only.
These arcs are bidirectional, with a connected four-cycle on columns
2 and 3 and two attachments from every remaining slot. The states
are uniform. Thus both opposite vertices $c_j$ have triangles on
the selected points $h_{\sigma0j},h_{\sigma1j}$. For sign $\sigma$
all guards and all $h_{\sigma ij}$ give an independent 32-set in
the two home rows.

For clarity, the core triangle types are $a_i c_j h_{\sigma ij}$,
$c_j h_{\sigma0j} h_{\sigma1j}$, and the two triangles on a guard's
pair with third point the guard or $a_i$. In order the colour splits
follow from opposite link/contact colours, different $c_j$ contacts,
different guard contacts and different $a_i$ contacts. Matched ends
have disjoint link contacts and no common guard or $h$ neighbour.
A same-sign edge requires a low column, where a cross-sign common
neighbour would need both indices or would use a matching edge
with no such second edge. A guard's bare anchor misses its pair.
These checks exhaust the triangles, every marked edge occurs and
no triangle has a fourth common neighbour. Distinct copies have no
mutual prescribed edges. There are 100 marked edges per copy counting
its link contacts, before adding any sender.

**Path class.** The two labels of a path slot see different anchors
and different path points. No device sees $Q$. A path singleton permits
a full signed choice from every slot and hence every block. For $a$
selected path points in a safe set, each of their $\binom a2$ pairs
empties $w$ slots of its own block. With the refund at most $k$ this
costs at least one. Thus the class together with $Q$ contributes at most
$$
 b-1+a-\binom a2\le b.
$$
Each missing leaf unit costs one more. With $v$ vacant core slots
the additional loss is at least $(v-k)_+$. In particular an opposite
link forces $v\ge2k+2$, costing at least $k+2$, and a trace at
deficit $i$ confined to this class and $Q$ leaves at least $k+2-i$
copies full. Every selected home link excludes all leaves of its own
type. The distinct block charges add.

**Targets.** For an ordinary group of size $l\le t$ with $a>0$
selected leaves, suppress unary nodes in the union of paths to
these leaves in the full binary tree. The resulting tree has $a-1$
branch nodes. Each loses its pair. Thus fillers, pairs and leaves
together contribute at most $(b-l)+(l-1)-(a-1)+a=b$, and at most
$b-1$ for $a=0$. This includes $l=1$. Every single leaf can attain
$b$ with all fillers and a compatible end of each pair. Designated
pairs have only $b-2$ fillers and require both leaves for equality.
Each absent filler subtracts one from the corresponding bound.
Use disjoint groups of $w$ private filler neighbours for the four
link vertices. Tree mates see disjoint child sets and receive
disjoint path pairs. The pairs $(2j,2((j+1)\bmod s)+1)$ partition
the path and have distances 3 or $2s-3$. Each point therefore
sees at least $\lfloor(b-t)/s\rfloor$ fillers per target class.

**Bulk.** In Host each class of size $n$ has four designations.
The two cross edges $r_0c_1,r_1c_0$ are disjoint and have no common
neighbour at their ends. Each pair $r_i,c_i$ used as a target is
independent. Only ordinary leaves have tree contacts. In Hybrid
remove both edges. In class $\sigma$ use $X_\sigma$ of size $n$
and for each shore $i$ a group $D_i^\sigma\subset X_\sigma$ of
$d_\sigma+2$ designations alternating between the two link vertices,
plus $d_\sigma$ blockers $B_i^\sigma$ outside $X_\sigma$.
Every blocker sees the whole corresponding designation group and the
two endpoints of each of $w$ disjoint anticomplete grid paths for
shore $i$ from Grid §1. This neighbourhood is independent. The only
bridge joins path position zero to an ordinary singleton target $e$
of $X_-$, which has no tree or link contact. Thus there is no common
neighbour. With cyclic shifts $0,\ldots,k$ modulo $d_\sigma+2$
between the shores, every designation has $w$ distinct partners,
also in the reverse direction. There are $O_k(h^2)$ target classes
when $w\le d_\pm\le h^2$. These checks together with Grid ensure
that only the core and root triangles exist before live attachments.

## 2. Sampling on the quotient

Include any live classes from §4 first. Contract the $w$ independent
leaves in each leaf block to one point for sampling. Use union of
neighbourhoods in the quotient, so a common neighbour even via
different lifts is a prohibition. The sample ground is $P_*=P-Q$
after contraction. Eligible pairs run across classes, are nonedges,
have no common neighbour anywhere including outside $P_*$, and do
not join a target to its own class. The destinations are the units
above, one quotient label per unit. Every external source in $P_*$
is listed for each old class except a member of that class's own
target. In particular a tree endpoint is still listed to expand
into the rest of its bulk. Extra classes receive no expansion tests.

Use $\gamma=1/(4M)$, $\eta=\gamma/(1000w)$ and
$H=\lceil\eta n_0\rceil$. I checked the following bounds directly.

* There are $O_k(h^2)$ classes each of order $O_k(n_0)$ and each
  destination has at most $2n_0$ units. On $P_*$ the prescribed
  graph has $O_k(h^{22}\log h)$ edges and degree $O_k(t)$.
  A leaf reaches $O(\log h)$ ancestor endpoints, hence
  $O(t\log h)$ further points. An endpoint reaches at most $t$
  leaves and its mate, then $O(t\log h)$ points. Hybrid adds
  $O_k(h^4)$ edges of degree $O_k(h^2)$ away from these tree
  vertices. Devices, even after contraction, have fixed size.
  The resulting radius-two loss is $O_k(t\log h+h^4)=o(n_0)$.
  Squaring the maximum degree would give no such conclusion.
* Each sampled point has at most two path contacts. Each path
  vertex sees $O_k(h^2 n_0/s+s+1)=o(n_0)$ points by cycling,
  the path blocks and the one optional bridge. At each link
  vertex all but $O_k(h^2)$ contacts lie in one path class.
  For two $H$-sets on disjoint collections of classes at least
  one misses that class. The link loss is $O_k(Hh^2)$ in total,
  and the symmetric target bans cost at most $2Ht$ counting from
  the targeting endpoint. Thus the losses sum to $o_k(H^2)$ and
  at least half the pairs qualify.
* Into an ordinary bulk pool the target ban costs at most $t$
  and common links cost nothing. Into a filler pool the target
  has already been exempted and at most $4w$ fillers touch links.
  Both types have $n_0+o(n_0)$ candidates. Into a path class every
  external source sees at most one home anchor, including contracted
  sources and sender vertices. At least $\lfloor D/2\rfloor$
  units survive the link restriction. After all other losses each
  required list has at least $\gamma n_0$ choices.

Sample independently with probability $\rho=h^{-19}$. The upper
tail $(e\mu/a)^a$ gives total added degree $O_k(h^3)$ per vertex
and at most $10h$ into each destination with high probability.
The lower half-tail $e^{-\mu/8}$ follows by Markov on $2^{-X}$.
Large tests have mean at least $\eta^2 n_0h/2$, against
$\exp(O_k(n_0\log h))$ choices. For $1\le z\le3\eta n_0$ listed
sources exclude any $\le10wz$ destinations. This costs at most
$0.03\gamma n_0$ per source. The mean is at least $z\gamma h/2$.
The probability some test has fewer than $z\gamma h/4$ edges
is bounded by
$$
 \sum_{z\ge1}\exp(O_k(z\log h)-z\gamma h/16)=o(1)
$$
where the uniform counting constant includes choices of up to
$10wz$ exclusions. This is where fixing the block size first matters.

**Deletion audit of [Separation §3](../../Components/Separation.md).**
Remove all sampled edges of every triangle. One sampled edge alone
cannot complete a triangle. For conditional bounds expose only the
sampled star at the vertex under test, use the stated bounds on
that star and average, adding the bad-star probability separately.

| Cause of an incident deletion | Simultaneous bound |
|---|---|
| Three sampled edges | Internal edges of a sampled neighbourhood have conditional mean $O_k(h^6\rho)=O_k(h^{-13})$. Four anywhere cost $O_k(h^{22-52})$. At most six spokes are lost. |
| Prescribed edge opposite the centre | Two disjoint edges in a sampled neighbourhood cost $O_k(h^{22}(h^{22}\log h)^2\rho^4)=o(1)$ by an unconditional union bound. Every ordered pair has at most 60 sampled neighbours of the first prescribed-adjacent to the second, since the mean is $O_k(h^{-1})$ against $O_k(h^{44})$ pairs. The ends of one edge cover all such edges. At most 122 spokes are lost. |
| Prescribed edge incident at the centre | Sampled neighbours in a destination and prescribed neighbours are disjoint. Cross edges are unexposed, with mean at most $10h\,O_k(t)\rho=O_k(1)$. The tail at $\lceil\sqrt h\rceil$ beats $O_k(h^{24})$ choices. |

Thus at most $128+\lceil\sqrt h\rceil=o(\gamma h)$ spokes are lost
per star per destination. Each small test stays positive outside
any allowed excluded set, giving at least $10wz$ distinct neighbours.
For arbitrary large tests the **global** expected triangle count is
$O_k(h^{66}\rho^3+h^{44}\log h\,\rho^2)=O_k(h^9+h^6\log h)$.
With probability tending to one deletion costs at most $3h^{12}$
edges, negligible against $n_0h$. Fix one outcome. Lift each surviving
edge completely between fibres. A triangle would project injectively
on its three vertices, since fibres are independent. Hence lifted
edges remain bare, degrees grow by at most a factor $w$, and all
one-class witnesses with $Q$ or their own targets are unchanged.

## 3. Every ambient-safe selection

Let $I$ be its exterior portion, including any selected extra vertices.
If $|I|>C/7-3$ then off $Q$ the projection has at least
$(|I|-s)/w>(1/(7w)-o_k(1))n_0$ points and avoids every sampled edge.
This is above $4H$. As in Grid §3, accumulating classes forces one
class with at least $H$ points and fewer than $H$ outside. It cannot
be an extra class of order at most $n_0/(32w)$.

Let $j$ count actual off-path outsiders on that class's list, and $z$
their distinct images. Then $j/w\le z<H$, within the expansion range.
At least $10wz\ge10j$ distinct units are entirely missed. A contracted
unit costs one in its own block because lifting excludes all $w$ leaves.
Put $a=|I\cap Q|$.

| Dominant class | Upper bound for the exterior size | Accounting |
|---|---|---|
| Host bulk | $b-2-9j$ | Two disjoint matching losses, plus ordinary losses. To pay chosen links instead count their different absent designations from $n$, without adding the two matching losses again. |
| Hybrid bulk $\sigma$ | $b-2r_0-\ell-9j$ | If $r_0$ shores have blockers selected, at most $r_0d_\sigma$ blockers exclude $r_0(d_\sigma+2)$ designations. The $\ell$ links on remaining shores exclude different further ones. At most $2r_0+\ell$ links occur. Ordinary losses are separate. |
| Path class | $b-9j$ | Use §1 with the expansion losses in leaf blocks. For other simultaneous charges use distinct blocks or charge only once. |
| Target class | $b+j+a-10\max(j,a)\le b-8\max(j,a)$ | Its own target is included in §1 and exempt from $j$. At least $a\lfloor(b-t)/s\rfloor/2\ge10a$ fillers are absent. These can coincide with expansion losses. |

For $|I|\le b-5$ all six boundary labels fit the numerical bound
$b+1$. Above this threshold $j=0$, and also $a=0$ in the target case.
The bulk link payments are in the table. A path class pays for each
home link with a distinct missing unit of the matching type and
for both possible opposite links by the core loss. A target class
pays one distinct filler per link. At most one of the root and $p$
can occur. This proves the cap without signing the ambient graph.
A single path point with a full signed completion and the root
attains $C$. For Hybrid the two parity choices with the corresponding
$X_\sigma$ also give tops. The bridge respects these choices.

Every independent trace on an original terminal sign is safe.
At size $b-i$ for $0\le i\le2$ it has no listed outsiders, misses
at most $i$ whole units of its dominant class, and uses no extra
label. Host bulk has no top or near. Hybrid bulk at deficit at most
one has no blocker and misses at most $i$ points of $X_\sigma$.
A path top uses $Q$. Each full core supplies **one distinct signed
hit per opposite link** by its two triangles, since the internal
edges of the selected pairs cannot have the chosen sign. A target
top includes all fillers and at least one ordinary leaf or both
designations. These conclusions cover every independent trace,
whether or not it was planted. For larger traces above $C/7-3$
meeting the extra vertices in $a_0>0$ points, $j\ge a_0$ gives
$|I|\le b-8a_0$ as claimed.

## 4. Live quantifiers and a stronger copying bound

I use the finite Folkman seed and Hales–Jewett theorem as in
[Live](../../Components/Live.md) and
[10 §7](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/README.md).
Here are the dependency checks for [Forced §1](../../DegreeThree/Forced.md).

* Delete a vertex of a vertex-minimal K₄-free graph arrowing two
  triangles. In any good colouring of the remainder, a link edge
  $ij$ of colour $c$ implies $(i,c)\to(j,1-c)$ and its contrapositive.
  Unsatisfiability gives mutually reachable opposite literals, since
  otherwise choosing the later component for each complementary pair
  in topological order respects all implications. These two walks
  unroll to odd cycles of length at least five with a common start
  and opposite starting colours.
* Use separate edge and triangle copies and such a cycle pair per
  good colouring, all projecting to the remainder. Process the two
  fibres of each edge in turn. In the bipartite power, a Hales–Jewett
  line embeds the two fibres as an induced copy, since a variable
  coordinate preserves distinctness and nonedges. Attach a whole
  copy with all other vertices fresh along each line. The projection
  preserves K₄-freeness and permits a pullback colouring. Restricting
  backwards yields a copy homogeneous over every edge. Its triangle
  copies make the induced colouring of the remainder good.
* For each cycle pair in these copies add separate independent centres.
  Alternating spokes with the one equal pair opposite the closing
  edge extend any good base colouring. Identifying the centres in
  each pair preserves K₄-freeness by the induced cycle union. After
  all identifications the homogeneous copy forces opposite colours
  on a common spoke. Just before the first failed identification
  these spokes must differ, since equality would descend. Chaining
  this sender on a path of six or seven edges supplies either relative
  colour and distance at least four. The outer ends of each adjacent
  pair are nonadjacent, so labelling private vertices by the middle
  index allows steps of at most one. Colour inversion gives both
  assignments.

Before sampling, force the $4+100(4k+4)$ old marked edges off the
root relative to one reference edge. Private interiors meet old
vertices only on one edge per sender. Distance prevents unintended
triangles and every new vertex sees at most one link per shore.
All sender and reference vertices fit in one extra class for large
$h$. Strip nontriangle edges of the minimal seed, preserving arrowing
and colourability after one deletion. Pack $0\le d\le h^{22}$
disjoint whole seeds into classes of size at most $n_0/(32w)$.
A full class misses that bound by less than one fixed seed order,
so there are $O_k(h^2)$ extra classes, $O_k(h^{22})$ extra edges
and bounded prescribed degree there. They all send into every old
destination. Tests between disjoint class collections include them.
Nothing in §§2–3 grows with $d$ beyond those bounds.

All seed-crossing edges are bare. The rest is colourable. Each
minimal noncolourable marked witness therefore lies within one
intact seed and uses every vertex there. One live deletion makes
it colourable forever. Every adaptive live route deletes exactly
one vertex per seed. Senders survive, so the old signs off the root
are fixed up to simultaneous inversion. Extend colours arbitrarily
to bare edges when using the sender theorem. Along the alternating
link a spoke forces the opposite colour at the other end of the
link edge matching that spoke. Iteration gives the two opposite
constant shore choices. Either works. Extra contacts at anchors
occur in none of the planted witnesses or repair rows.

In fact sample once with $h^{22}$ seeds and retain **any subset
of whole seeds** before starting a route. No old marking changes.
Large tests restrict and all old destinations remain intact. This
yields compatible hosts of every specified debt in the range.

For copying let $S$ be all surviving extra vertices on either side.
The boundary has a perfect matching, hence at most three independent
vertices. For an independent set $I'$ with $a_0=|I'\cap S|>0$
and $|I'|>C/7$, §3 gives $|I'|\le C+2-8a_0$. It follows that
$|I'|+6a_0\le C$, also true for smaller sets by $7|I'|\le C$.
Blowing up each vertex of $S$ into itself plus six independent
copies and lifting old adjacencies completely is triangle-free.
The exact independence number is the maximum of this weighted
size by projection and taking whole fibres. This verifies
[Batches §2](../12-synthesis/Batches.md) and pays $d$ since
$|S|\ge d$. The proof survives signed exterior edge additions
and changed boundary incidences if the old graph is still capped
and triangle-free and the boundary rank is still at most three.

**Strengthening on these same hosts.** One can add $10w-3$ copies
of **each** member of $S$ simultaneously. The small-set cutoff is
now $C/(10w-2)$. Above it the exterior has more than
$C/(10w-2)-3$ points. Its off-path projection still exceeds $4H$
because $M\ge w$ and $4w\eta<1/(10w-2)$. Extra dominance is
impossible since $s+n_0/(32w)+wH+3<C/(10w-2)$ for large $h$.
Keep the full loss $10wz$, with $z$ as in §3. In the target case
the path costs at least $20wa$ fillers for large $h$. Thus the
net loss after adding its $a$ points is at least
$\max(10wz,20wa)-a\ge(10w-1/2)z$. The other cases give at least
as much before the outsider refund $j$. The $a_0$ extra labels
are singleton fibres, so $z\ge a_0$ and $j\le a_0+w(z-a_0)$.
Hence
$$
 |I'|+(10w-3)a_0
 \le C+2-(10w-1/2)z+a_0+w(z-a_0)+(10w-3)a_0
 \le C+2-\tfrac32 a_0 .
$$
For $a_0\ge1$ integrality suffices. At $a_0=0$ use the old cap.
This argument is specific to the proved expansion and class sizes.

## 5. A stronger transversal statement

For both constructions one may replace the path pairs in target
classes by cyclic repetitions of $(i,i+3)$ for $0\le i\le2s-4$.
Consecutive pairs, including the wrap, are disjoint for $s\ge4$.
Each path position occurs once or twice per period. The filler
lower bound becomes $\lfloor(b-t)/(2s-3)\rfloor$, still sufficient
even for §4, and the upper path loads in §2 are unchanged in order.
All other charges and all planted witnesses persist.

In this variant the size lower bound in Host and the containment in
Hybrid hold even for **induced-five-cycle-free** top transversals
using at most $k$ old labels. Indeed Grid §5 forces all of $Q$,
and a target-class point with its two contacts and the intermediate
positions induces a five-cycle. The remaining forcing uses only
top hits. A bipartite minimum attains each bound. The original
wrap pair can have distance $2s-3$, so this stronger assertion is
made for the modified prescription only.
