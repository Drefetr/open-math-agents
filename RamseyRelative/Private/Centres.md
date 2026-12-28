# Contact sets after removing all shared centres on one sign

Use [Pivot](Pivot.md), with the two fixed exteriors on the same labels
$P$. Write $W=R\cup B$ and $b=C-1$. Assume for this note that each
exterior point seeing both shores in the host sees them in the same
colour. This condition is automatic in an unrepaired case with at most
one common exterior neighbour per cross pair. Indeed an absent shared
centre on a missing pair already pays by [Split](../Alternating/Split.md).
Mixed contacts with differently coloured spokes require separate work.

A point seeing both shores then sees exactly one cross pair. Otherwise
it sees at least three link vertices all in one colour. These contain
a link edge of that colour, giving a monochromatic triangle. Each centre
belongs to the sign missing its cross pair.

## 1. Two contacts outside each anchor shore

Fix one sign $H$ and let $J=H[P]$. At $w\in W$ let $A_w$ be the original
exterior row. Let $X_w$ be the centres of this sign at $w$ and $Y_w$
the centres of the other sign there. Define
$$
 B_w=(A_w-X_w)\cup Y_w\cup
   \{y\in P:\exists x\in X_w,\quad wy,xy\text{ both opposite-colour}\}.
$$
Write $U_R=\bigcup_{w\in R}B_w$, $U_B=\bigcup_{w\in B}B_w$ and
$U=U_R\cup U_B$. The last term records alternative witnesses to the
contacts removed. The $B_w$ need not be independent.

$U_R$ avoids **both** original rows on $B$, and conversely.
This follows from the common-colour assumption. Moreover $U_R\cap U_B$
is exactly the union of opposite centres. Each top meets each $B_w$.
Each near set meets both $U_R$ and $U_B$.

To prove the hitting claims, an independent exterior set $I$ missing
$B_w$ can safely take $w$ along with $v$. All bare contacts were
kept. Any triangle with two points in $I$ uses an opposite exterior
edge, so at least one of the two spokes has the chosen colour.
Its endpoint $x$ belongs to $X_w$. The other endpoint cannot also
belong to $X_w$ because centres on a single pair are host-independent
by K₄-freeness. Thus it has opposite spoke colour and is among the
recorded witnesses. This rules out the triangle. If $I$ misses both
sets for a shore, the two link vertices can be inserted together
with $v$. The size bounds follow from the original safe cap.

In particular, removing a single point from a top shows that each
top meets each $U_R,U_B$ in **at least two distinct points**.
Hence in a failed repair each $J[U_R],J[U_B]$ contains two
vertex-disjoint edges. Otherwise all edges on that support have
a common endpoint, if there are any, by triangle-freeness.
Discarding this endpoint gives an independent top transversal
outside the opposite anchors, and [Pivot](Pivot.md) applies.
More generally every vertex cover of either induced graph must
contain the corresponding projection of some top, including at
least two points. Its complement would otherwise pay.

## 2. Opposite-colour wedges cannot coexist at singleton intersections

A near set $I$ meeting $U$ in just one point $y$ forces a specific
pattern. The point $y$ belongs to both shore supports, so it is an
opposite centre. For each endpoint $w$ of its retained pair there
must be an $x\in I\cap X_w$ with $xy$ of the opposite colour.

Indeed the other member of the shore of $w$ can be inserted safely
into $I$ with $v$, since its support is missed. Adding $w$ would
now overflow. The only obstruction is a triangle through $w$.
There is no bare contact, since $y$ is a centre. The triangle
argument in §1 therefore forces precisely the claimed edge to $y$.
The two forced edges run to the two distinct missing pairs.

Suppose now that the four common host intersections are singletons,
each a centre in the sign missing the pair. Label the centres by
their cross pairs, so the four pairs are cyclically ordered by
sharing an endpoint. The preceding near set forces **both** perimeter
edges incident with $y$ in the colour of $y$. If both signs had
such a near set, their two centres would be consecutive, since the
colours alternate. Their common perimeter edge would have to take
both colours. This proves the following simultaneous conclusion.

**On at least one sign every near set meets its own $U$ at least
twice, and every top meets it at least three times.** The top claim
follows by removing one contact. More precisely, on either sign
a top with just two contacts forces the entire four-cycle of centres
in that top and all four perimeter edges of the opposite colour.
Delete each of its two contacts in turn and apply the near-set rule.
For nonsingleton intersections the same conclusion about the
two lower bounds holds whenever one sign has no opposite centre
with the two required incident opposite-colour edges to centres.

## 3. What happens at $C-3$

On any sign let $S$ be independent of size $b-2$ outside $U$.
There are no bare contacts or one-link triangles into $S$ by §1.
Adding all of $W$ must fail, forcing a centre in $S$. It belongs
to the chosen sign since all opposite centres were placed in $U$.
If $S$ also misses the row of $p$, try each triple of $W$ together
with $p$. No new triangle via $p$ is possible. Each triple contains
just one pair missing in this sign. Hence $S$ contains centres of
**both** missing pairs. This complements the
[original four-row rule](../Shared/Completion.md#3-one-outside-transversal-and-the-path),
which forces centres on the other sign outside the unmodified rows.

On a sign with the two lower bounds of §2, every such $S$ is
maximal independent in **all** of $J$. Adding even one point
would give a near set with at most one contact. For every independent
$T\subseteq P-S$ one has the exchange bounds
$$
 |T|-|N_J(T)\cap S|\le
 \begin{cases}
 0 & |T\cap U|\le1\text{ or }T\text{ misses either shore support},\\
 1 & |T\cap U|\le2\text{ or }T\text{ misses some } B_w,\\
 2 & \text{otherwise}.
 \end{cases}
$$
Use the first applicable line. Indeed the untouched part of $S$
together with $T$ is independent and has exactly the same support
contacts as $T$. For example, if two vertices outside $S$ each
have the same unique neighbour in $S$, both must lie in $U$.
They are nonadjacent by triangle-freeness, so the first exchange
bound would otherwise fail.

## 4. Controls

Run `python3 -B RamseyRelative/Private/centres.py` at repository
root. The two families use $v,p,W$, one centre per pair and every
choice of absent, red or blue perimeter edges. At $p$ each centre
contact is absent, red, blue or bare. The second family also has
one private opposite-colour witness at each link vertex. Filter
by actual marking, K₄-freeness and triangle splitting. Compute
the safe cap by enumerating subsets avoiding bare edges and full
triangles. Check both signed exterior lists at all three levels.

| Order | Hosts | Tops | Two-contact tops | Near | One-contact near | Lower outside support | Also missing $p$ row | Maximality checks on qualifying signs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 2,906 | 18 | 18 | 906 | 124 | 228 | 82 | 122 |
| 14 | 2,906 | 0 | 0 | 453 | 0 | 0 | 0 | 0 |

These controls include both thin patterns. The simultaneous
conclusion is a structural restriction, with no claim of
impossibility of the remaining exterior data.
