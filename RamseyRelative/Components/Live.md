# The lower obstruction with genuine live debt

**Theorem.** Fix $d\ge1$. There are connected noncolourable
K₄-free hosts of exact safe cap $C$ on which every live route to
colourability has length $d$. After **each** such route, in
**each** good signing and for **all four** choices of sign and
anchor shore, the conclusion of [Obstruction](Obstruction.md)
holds. In particular outside bipartite transversals exist and all
upper seven-site tests pass together, yet the lower test always
fails with the original anchors. The whole debt can separately
be recovered on either sign with all old pairs fixed.

The two exteriors are connected. Their minimum degrees, the minimum
degrees of the two whole sides off the root, and the terminal
order-to-cap ratio can all tend to infinity.

## Adding a bounded marked part

Do this in [Obstruction §2](Obstruction.md#2-the-planted-graph)
**before** the bare edge selection. Only the four link edges
and the two fixed 40-point cores with their link contacts need
prescribed colours away from $v_0$. Their number is independent
of $h$. Use the construction of
[Bipartite/Live §1](../Bipartite/Live.md#1-marked-edges-and-live-deletions).
Its two mathematical inputs are as follows.

* A vertex-minimal K₄-free edge-Ramsey graph for two triangles
  exists by Folkman's theorem, recalled in
  [Lange, Radziszowski and Xu](https://arxiv.org/abs/1207.3750).
* Use the paper proof of [distant signal senders](../DegreeThree/Forced.md#1-a-k₄-free-device-forcing-relative-edge-colours),
  which uses the [Hales–Jewett theorem](https://annals.math.princeton.edu/2012/175-3/p06).
  These are K₄-free colourable graphs forcing equality or
  inequality between the colours of two edges at endpoint distance
  at least four, with both allowed assignments extendible.

Take a new reference edge. Attach a separate sender between each
marked edge away from the root and this reference, enforcing its
prescribed colour up to simultaneous interchange. Interiors are
private. Add $d$ disjoint copies of the vertex-minimal graph,
discarding any edge in no triangle there. Call all new vertices
together $D$. Their number depends on $d$ but is constant as
$h$ grows. No private interior point can make a triangle outside
its sender by separation of the signals. Each such point sees
at most one vertex of each shore, since its only possible old
neighbours are endpoints of a single old edge. No added point
sees $v_0,p$, a path point, a bulk point or a filler at this
stage. This preserves K₄-freeness and the marking of the old graph.

The new vertices form one extra class of $P_*$ with empty filler
set and empty external list. They count as external vertices
in **every old** list. The eligibility estimates of Obstruction
§3 persist. The induced prescribed graph gains only boundedly
many edges, the new vertices meet at most one link vertex per
shore, and they are not targets. Apply [Separation](Separation.md)
with this extra class. The only further optional modification is
to join $p$ to $h$ nondesignated points of $X_+$ after the
selection. These edges are bare since $X_+$ is independent and
none of its points sees $v_0$.

## Caps, routes and signings

The extra class cannot dominate a large safe set. In the proof
of Obstruction §4, every selected member of $D$ counts among
the external points losing at least ten fillers per point
collectively. Thus the upper bounds hold on the entire ambient
graph with no signing of the noncolourable copies required.
The old size-$b$ witnesses with $v_0$ adjoined remain safe, since
they avoid $D$ and all their internal pairs are unchanged. In
particular $C=b+1$ remains exact.

A live deletion chooses a vertex belonging to a remaining
minimal noncolourable marked witness. All connections between
the $d$ copies and the rest are bare. The rest is colourable
by the original prescription and its sender extensions. Hence
every minimal noncolourable witness is within a single intact
copy and uses all its vertices, by vertex minimality. Any one
deletion there makes that copy colourable. This proves the
route assertion, including for adaptive choices of live vertices.

No sender is damaged. Every good signing therefore agrees on
the prescribed part up to colour interchange. One may assign
arbitrary colours to bare edges when applying sender rigidity,
as they occur in no triangle. Around the alternating four-cycle,
one spoke colour forces the opposite colour at the other end
of the link edge matching that colour, and this propagates
around the cycle. Either of the two opposite shore orientations
at the root works for the argument.

On each remaining side, independent sets are ambient-safe.
The rank classification and all forcing tops in Obstruction
§§4–5 therefore persist. The new members of anchor rows do not
occur in the planted tops or the row choices of §§6–7. This
gives the claimed failure and one-contact repair, including
after any of the permitted changes of signing.

The added bare edges give every surviving vertex of $P_*$
at least $h/10$ neighbours in a surviving bulk class, using
the opposite class for a bulk vertex. The path vertices
see at least $\lfloor(b-t)/s\rfloor$ fillers each. The four
link vertices see their old fillers, and $p$ has the optional
neighbours. Connectivity follows as in Obstruction §3. There
are $\Theta(h^2)$ ordinary target classes of size $\Theta(n)$
while $C\sim n$, proving the ratio assertion.

## Recovering all lost vertices

Restore the $d$ deleted vertices with just their incident edges
from the bare selection, keeping all old pairs. There are no
new-new edges because $D$ is a single class. The restored
neighbourhoods are independent even in the host by bareness.
An independent set respects every selected bare edge, so the
large-set and small-set estimates still apply to its exterior
part including the restored vertices. On the old planted
classes and boundary it is safe by the terminal signing.
The cap calculation in Obstruction §4 requires no restriction
within $D$ and charges these points solely as external vertices.
Thus this construction restores the full debt at cap $C$.

In particular these examples are not candidates for failure of
the Ramsey-relative comparison. They do not impose extremality,
bare completion, or independence-criticality of the terminal sides.
