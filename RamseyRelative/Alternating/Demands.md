# Both signs can require the same contact at both endpoints

Here are K₄-free hosts in which the original supplement test and
both [diagonal repairs](Split.md) fail at once. The failure is
of these sufficient criteria. In fact a different **adjacent**
two-vertex repair preserves the entire old graph off the root on
both signs. The sizes below come from the gadgets alone and play
no role as Ramsey thresholds.

One version has conflicting singleton demands from maximum traces.
In a second version **there are no maximum demands at all**, and
each conflict comes entirely from the near-maximum traces. In both
versions the examples can be made invariant under adding arbitrary
edges to the exterior while preserving its triangle-freeness and
using the same rows. We first treat one specified good signing.

## 1. Construction

Start with the 14-vertex part with both diagonals of
[Example](Example.md). Use $d_{ij}$ for its four switches
(called $a_{ij}$ there), $g_w$ for its guards, $U$ for their set.
A private pair comprises a left and a right vertex, joined by a
bare edge, with $p$ joined to the left vertex. Their other contacts
are specified below.

For each link edge $e=ac$ of colour $k$ do the following.

* Make three private pairs with right vertices $x_e,y_{e,a},y_{e,c}$.
  Join $x_e$ to $a,c$ in colour $1-k$.
* For $w=a,c$ join $y_{e,w}$ to $x_e,w$ in colour $k$.
  Make a new vertex $t_{e,w}$ and join it to $g_w$ and to the
  two left mates of $x_e,y_{e,w}$. In the near version only,
  also join it to $g_{w'}$ for the same-shore companion $w'$.

Call these eight new $t$ vertices events. For every unordered pair
of events orient it arbitrarily as $(t,u)$. Also take all $(t,u)$
with $t$ an event and $u$ either $p$ or a switch. For each such
pair make another private pair, joining its right vertex to $t$ and
its left vertex to $u$ (already present for $u=p$). This gives
$m=12+28+40=80$ private pairs, hence order $14+8+2m=182$.

There are no more edges. Outside the original triangles the only
triangles are $acx_e$ and $wx_ey_{e,w}$. This follows from the
neighbour lists, in particular the two contacts assigned to the
left and right of a constraint pair are different, and no event
sees $p$ or a switch. These triangles split and there is no K₄.
All new edges without a specified colour are bare.

## 2. Safety and a different repair

The exact safe cap is $C=5+m$, attained on both signs by $v,U$
and all left vertices. For the upper bound a safe set uses at
most five old vertices and at most one vertex per private pair.
If it uses $j\ge1$ events then at least $\binom j2\ge j-1$
constraint pairs are empty. Selecting $p$ or any switch empties
at least $j$ more. Otherwise fix a selected event $t_{e,w}$.
If $w$ is absent then the old pair $w,g_w$ is empty, reducing the
old bound by one. If $w$ is present, the two left mates are
excluded and the triangle $wx_ey_{e,w}$ precludes taking both
right vertices. This loses another private pair. These losses
are disjoint from those on constraint pairs and prove the cap.

For an independent $C$-set off $v$ the same argument gives **five
old vertices**. Indeed with events but no $p$ or switch, only
four old pairs are available, and one more pair is lost, old or
private. With $p$ or a switch the event count is already paid in
full. Every old independent five-set off $v$ meets both shores.
Without $p$ this follows by adjoining $v$ safely if a shore is
missed. With $p$ the guards are excluded. If $R$ is missed then
both switches labelled in $R$ are needed in addition to one
choice from each of the two pairs $s_j,h_{s_j}$, in the notation
of Example. Those two switches are adjacent by a diagonal. The
other case exchanges shores. Hence $R,B$ are disjoint independent
transversals, and replacing $v$ by two adjacent vertices with
these neighbourhoods gives the desired $N+1$ vertices at cap $C$.

## 3. The two ranks

Write $b=C-1$. The exterior set $U$ together with all left vertices
is an independent $b$-set on both sides. It is exactly the bare
neighbourhood of $p$ besides $v$, so the original supplements fail.
For each $r_i,s_j$ replace $g_{r_i},g_{s_j}$ by $d_{ij}$ and
change left to right in every constraint pair with $u=d_{ij}$.
This gives an independent $(b-1)$-set on both signs avoiding the
two endpoint rows, defeating the first diagonal test.

Now fix $e=ac$ of colour $k$ and $w\in\{a,c\}$. Start again
from the common exterior maximum.

1. Replace $g_w$ by $t=t_{e,w}$. In the near version delete
   $g_{w'}$ as well.
2. Change left to right at $x_e,y_{e,w}$ and in all constraint
   pairs whose left vertices see $t$.

This set $I$ is independent on sign $1-k$. Its only internal
host edge is $x_ey_{e,w}$ of colour $k$. Its size is $b$ or
$b-1$ respectively. Its only contact in the sign-$(1-k)$ row
of $w$ is $x_e$, and in the near version it misses the entire
companion row. Thus it is eligible, and its demand is $\{x_e\}$.
Both endpoints require this same point. All four cross pairs
fail the partition test on the sign missing their edge.

In the near version every top set on either exterior contains
all four guards. Indeed an exterior top using a switch needs
four old exterior vertices since any events are paid in full.
But $U$ is the only old exterior four-set with the diagonals.
This also follows directly since a single switch excludes two
guards, and two compatible switches exclude at least three.
With events but no switch at most two guards remain and events
can give a net gain of at most one. Thus every top set already
meets every row at an exclusive point $g_w$. Ignoring the near
level here would incorrectly certify the partition tests.

## 4. Preserving chosen traces under exterior additions

Use the thirteen displayed sets, one common maximum, four common
near sets, and eight directed demands. For each set $I$ add a
private pair with right vertex $z_I$. Join every such right vertex
to **all** thirteen new left vertices. Also join $z_I$ to all of
$I$. If $I$ contains a host edge, colour the two incident contacts
to its ends in the sign on which $I$ is independent. All other
new edges are bare. Each new triangle then has one old edge
and two incident contacts of the other colour. No $I$ contains
a host triangle. New left vertices have no old contacts except
$p$, and the $z_I$ are independent, so the construction is K₄-free.

This adds 26 vertices and 13 to the cap by the disjoint pairs.
Every listed trace lifts by all new left vertices, which are
neighbours of $p$. Each lifted trace now has a common neighbour
$z_I$ in the relevant exterior, on both signs for the five
common sets. Thus no triangle-free supergraph of that exterior
can remove any designated trace. The same conflicts and near
witnesses persist. The projection argument of §2 still gives
the adjacent repair. These assertions concern the old rows,
with the extra left vertices extending the row at $p$.

## 5. Actual live routes

The fixed-sign failures also occur after every live route under
every terminal signing, if desired. Use the separated senders
of [Forced](../DegreeThree/Forced.md) on **all** prescribed marked
edges except the spokes at $v$, with a common reference edge.
There are no marked edges at $p$. The separated attachments preserve
the original induced part and do not mark any bare edge. Take $d$
disjoint minimal seeds and give each outside vertex a private bare
$K_{5,5}$ with all right vertices joined to $p$, just as in
[Example](Example.md). The seeds force exactly $d$ live deletions.
The signing on the part off $v$ is prescribed up to global reversal.
Each outside block increases the cap by five. Its right shore
survives all routes, and taking every right shore lifts all listed
traces, since they see no old vertex besides $p$. No right shore
member enters a link row. The two directed singleton demands
therefore persist even if a row intersection grows. The projection
of every independent cap set off $v$ must still attain the old cap,
so adjacent repair survives too.

To retain protection against exterior additions under **every** route,
make three private pairs per trace in §4 before attaching senders.
Each right vertex of the resulting 39 pairs sees all 39 left vertices
and its designated trace. The argument in §4 is unchanged, adding 39
to the cap instead of 13. After introducing the outside blocks,
join each of these right vertices to all outside right shores except
those whose block has a left vertex adjacent to it. All these extra
edges are bare. The newly joined vertices have no common neighbour,
since the old right vertices are independent and none sees $p$.
No outside left vertex sees two of the three copies for a given
trace. Indeed each private sender meets the old part at one edge,
whose endpoints cannot be two such copies, and the reference edge
is distant. Thus **any pair** of vertices of the lifted trace
has at least one surviving common neighbour among the three copies.
This suffices to preserve the entire trace under triangle-free
additions. The extra contacts do not meet a lifted trace at both
ends and do not enlarge a link row. The cap proof still uses the
same disjoint blocks and right shores.

[demands.py](demands.py) reconstructs the two small constructions and
their protected versions. Its safety check enumerates the old subset
and event choices, bounding the remaining choices by the disjoint
empty-pair counts of §2. It checks the row incidences and the common
neighbours directly. Senders and live routes use the proof above.
