# One assignment before the two completions

This note concerns [Common.py](Common.py), [Pair5.py](Pair5.py) and
[Compatibility.csv.gz](Compatibility.csv.gz). It is a necessary test.
The [separate structural proofs](README.md) are what exclude the parents.

## Data and signs

Use the historical original 33-high noncolourable branch and
[RoundTwo](../transition/RoundTwo.md). Here every witness spans A.
The input is the surviving transport of [round three](../round3/README.md).
A minimal witness Q, the critical union R and the induced marked graph
are distinct objects. At these origins the three excesses satisfy
\(F(Q)\le E\le e_0\). The common retained marked graph can have
\(E\le e\le e_0\). Its exterior support has size n at most two.

Apply [BeforeCompletion](../transition/BeforeCompletion.md) and
[Canonical](../transition/Canonical.md). The retrospective edits have
both signs on every triangle they touch. Minimise the positive count
on that fixed set, then reverse **the same signing**. Deleting negatives
leaves old bare edges and makes the positives bare. Every triangle
destroyed thus has a remaining bare pair. Safety in either host implies
original safety. No edited edge is critical by the colour extension
argument. All unchanged marked edges have unchanged witness triangles.
Later insertions are bare and create no triangles. Thus the marked graph,
A, E, e, the retained marked cut c and its exterior support agree. Each
active deletion leaves a good colouring. Diameter two and minimum degree
six are used only after completion.

Let the internal edit counts be \(i,l\) in positive and negative order
and the crossing counts be \(q,v\). Their sums are \((e_0-e)/2,c_0-c\).
The original degree slack on A is \(u_0=D_0-e_0-c_0\). The two debts
and internal bare counts before insertion are
\[
 d_+=D_0-2i-q,\quad d_-=D_0-2l-v,\qquad z_+=z+i,\quad z_-=z+l.
\]
Here z counts the original internal bare edges. The original bare cut
has size \(5a-D_0-2z\). Neither signed debt stands for a final debt.

[Paired3](../../integration/round3/v3/Pairs.py) already requires one z,
one original inactive deficit t₀ and one support entry, including its
two final deficit masks and sum floor. The source of those entries,
[Joint](../round3/Joint.md), prices local edits together but permits
different maximisers by price. Its z charge uses the least available z.
Its output masks do not store all ordered pairs. We start afresh at
the uncompressed entries, intersect with the published masks and use a
single two-coordinate population calculation.

## Shared active slots

At each active position allocate five units in nine categories.

| Units | Meaning |
|---|---|
| k | retained internal marked degree minus eight |
| j | retained crossing marked degree |
| s | original degree slack |
| I, L | original internal marked incidences edited positive, negative |
| Q, V | original marked crossing incidences edited positive, negative |
| r | original internal bare incidences |
| remainder | original bare crossings |

The totals of the first eight categories are
\((e,c,u_0,2i,2l,q,v,2z)\). On the first side the slack and internal
bare degree are \((s+L+V,r+I)\), on the other \((s+I+Q,r+L)\).
In particular, an original unit of slack cannot move to another active
vertex upon reversal.

Use [Joint](../round3/Joint.md) with the [Residual](Residual.md)
active-root calculation at rate 175/1000. On one side put \(u,p\) for
these two local counts. The active base debit is
\[
 (a-1)[84+58(k+j+2u)]+58(8+k)+116p.
\]
Add the extra debit in Residual._costs at \((k,j,u,p)\).
Use the stronger width-deficit sum \(2d-e-c=e+c+2U\) in the pure
charge, where \(U=d-e-c\). As in [Zero](../round3/Zero.md), refund
\(2(2u+j)(5-k-j-u-p)\) at this active vertex. Indeed an active
neighbour of a pure root costs at most this local deficit \(2u+j\)
before doubling, and it has exactly \(5-k-j-u-p\) bare exterior
neighbours. This replaces the older crossing refund. It is enough to
charge the additional \(4U\) at \(67-a-n-Z\) pure roots, where Z is
13 at order 26 and 8 otherwise, by Zero.

The code enumerates all weak compositions of five, adding the **two**
extra debits less refunds on each single column. It constructs an affine
lower bound by successive integer slopes, then directly asserts the
bound on every column. Sum the affine bound with the totals above.
Thus no alignment of active vertices is guessed. Adjacency and matching
of insertion slots are relaxed. This is a joint bound, not an assertion
of an integral active realisation at the affine minimum.

## Paired exterior score

Use the signed coefficients of Joint.profile with \(e+c\) and subtract
the extra [pure charge](Residual.md). The extra \(4U\) was handled
above. Use weight scale 1000. If a vertex has p bare and j marked
contacts to A, its two comparison degrees into A have square sum
at least
\[
 F(p,j)=(p+\lfloor j/2\rfloor)^2+(p+\lceil j/2\rceil)^2.
\]
Accordingly subtract the remaining active-root debit of Residual,
at scale 1000,
\[
 350[(a-p-j)F(p,j)+pF(p-1,j)+jF(p,j-1)] .
\]
The three terms count the three deletion types. For a pure vertex of
signed degree b at least ten use \(p\le17-b\). This follows by
containment in the corresponding completed pure neighbourhood and the
[completed caps](../../active_contacts/Coefficients.md), since both b and
p can only increase.

Add the price in Common.price times p on each exterior side and cancel
it against \(5a-d-2z_{\pm}\) on A. Subtract 585 per pure vertex
missing A and refund \(585Z\) per side. All these adjustments preserve
an upper bound on a necessarily nonnegative score.

Use [Joint.atoms](../round3/Joint.py) at each exterior vertex for one
original bare degree b₀, retained marked degree h and signed bare degrees
x,y. Its original marked degree is \(h+x+y-2b_0\). For signed bare
contacts p,q′ take the common original contact count
\(r=\min(b_0,p,q')\). Require the two gains to be at most
\(x-b_0,y-b_0\). Subtract 110 per gained contact and refund
\(110(c_0-c)\) globally. Using the greatest possible r reduces the
debit. Per-vertex limits by the transport-wide crossing counts remain
in the imported test. We relax the exact global equalities into prices
here. No mix of a forward maximiser from one original degree with a
reverse maximiser from another is used in the new sum.

For n = 1 apply [Mixed](Mixed.md) before grouping. The unique marked
exterior vertex requires final bare degree b satisfying
\(66-a\le4c+13b\). Every other exterior position is reached in at most
two steps. Each marked active neighbour reaches at most four more
exterior positions by the internal minimum degree eight. Each bare
neighbour accounts for itself and at most twelve more.
For n = 2 keep the order (5,6), with four and five marked neighbours
in A and a marked edge between the two positions. Their nonbipartite
five-link is a five-cycle, so at least two active neighbours are common.
The other \(65-a\) exterior positions number at most
\(14+b_6+13b_5\) and at most \(18+b_5+13b_6\) by the same count.
Since \(b_5\le8,b_6\le7\) and these rows have \(a\le30\), use
\(b_5\ge2,b_6\ge1\). No independence of a mixed link is assumed.

## Integer recurrence and projection

For each ordered triple of original, positive and reverse inactivity
masks, the labelled mixed slots contribute zero to X. Enumerate their
columns, and for each final inactive slot allow every deficit from zero
through five minus the maximum of its signed degree and its completed
floor. Promoted positions have deficit zero. Add their three deficits
by convolution, keeping the maximum **sum** of paired scores. If the
original mask has size m, append \(34-a-m\) original inactive positions
becoming pure. For each such slot and each original deficit the checker
verifies that an atom with both signed excesses zero attains a maximum.
Thus it suffices to convolve these positions by original deficit alone.

The \(33-n+m\) remaining positions are originally high and become or
stay pure. Retain the best joint column at each pair of signed excesses
\(((x-9)_+,(y-9)_+)\). Starting at (0,0) with value zero, add one
column at a time, maximising at each pair of totals. Prefix maxima on
the two axes give the best score subject to the two completed X budgets
by monotonicity. This uses integer arrays. The sentinel is −10¹²,
each step has magnitude below 10⁹ as asserted and at most 33 steps
are used. An attainable zero pair is always present. Unreachable cells
cannot win a prefix maximum or cause signed 64-bit overflow.

At each original z and exact labelled deficit choice intersect each
sign with the v1 Points bit set at the actual final debt, mixed count,
internal bare count and final deficit. Use [Completed](Completed.md)
at these same values. The final internal bare count on one side lies
between its signed count and that count plus half the decrease in debt,
rounded down. Reapply the [promotion credit](../transition/Promote.md)
at the actual t₀ and first-side deficit only. The resulting two masks
are L and R. For each set bit x of L intersect R with the **shifted**
sum mask S >> x, including the support-specific floor. Retain only y
bits reaching the nonnegative joint score in the prefix table.
Binary search uses monotonicity of that table, never contiguity of
the input masks. The top-pair shortcut checks existence for the z and
t₀ projections only and falls back to the full bit test if necessary.

Take unions after these tests. Equal contact and deficit data can be
combined when they give the same masks and high count, keeping the
least required score. It is attained by one alternative. A term can
also be skipped when an earlier term with the same high count and
no larger required score contains all three masks. This is set
containment on entire terms. The z and t₀ masks remain projections,
not independent choices conditional on an arbitrary surviving pair.

## Example before the structural tests

Transport 1 has original ID 106. The input minima 79 and 79 miss the
sum floor 159. The new charged test still admits (105,105) at
z = t₀ = 0, with no active edits, no final deficits and no retained
cut. Take sixteen active internal nines and ten eights, saturated,
and the following common exterior counts. Both signs have the displayed
signed degree and bare contact count. All contacts are original.

| Count | b₀ | Signed b | Contacts into A |
|---:|---:|---:|---:|
| 1 | 11 | 12 | 3 |
| 7 | 11 | 12 | 4 |
| 19 | 12 | 12 | 3 |
| 6 | 13 | 13 | 3 |
| 8 | 5 | 7 | 1 |

Both bare cuts total 114. The scaled active upper score is −199030600
and the combined upper score on these columns is 14267400. This only
illustrates the degree relaxation. It does not supply edges, a minimum
signing, or critical links. In fact [PathRank](PathRank.md) rules out
the needed individual order-26 witness. No numerical optimiser is
needed for any exclusion in this note.
