# Edits at a single retained exterior vertex

Apply only at n = 1 in the original minimum-positive signing, before
completion. Use [SmallCut](../transition/SmallCut.md) and
[Edits](../round3/Edits.md). All c retained crossings are at x and
no OO edge is retained marked. Write i and p for the number of edited
and positive AA edges, d and q likewise for crossings. Every positive
edit is uniquely positive in a triangle or flipping it saves a positive.
The output bounds the positive, negative and total edits incident with
x from below, including OO edits. Apply all three bounds simultaneously.
Unmentioned configurations receive no extra restriction.

## All d > 0 crossing edits positive

Let r of them meet x. Each of the other d−r needs a uniquely positive
triangle with a retained crossing. Thus each is in an x-column and the
chord from its exterior row y to x is negative. The columns in any such
row are independent by K₄-freeness. The graph of retained marked chords
on the c retained x-columns is nonbipartite, since otherwise its
bipartition signs all x-spokes in the reduced graph. Its independence
number is at most c−3 by an odd cycle of length at least five. Thus x
has at least f(r) = ⌈(d−r)/(c−3)⌉ negative edits.

Reverse all edited AA edges and the r positive crossings at x.
Triangles inside A or within row x preserve both signs when touched.
There is no triangle using an edited crossing at x and another row,
since every edited crossing outside x is in a retained x-column.
No AA edit meets a triangle in another row by the independence above.
Hence r ≤ i−2p. If i > 0 and p = 0 every edited AA edge needs a
positive crossing in a mixed triangle, necessarily at x, giving r ≥ 1.
Otherwise use r ≥ 0. Minimise r and f(r) at the two appropriate ends
of this interval. The sum r+f(r) is nondecreasing.

## Other cases

* If d = 1 and q = 0, a triangle on the negative crossing either uses
  a positive AA edge and a retained x-crossing in row x, or uses a
  positive OO edge to x in a retained x-column. For i = 0 only the
  latter applies. For i = p > 0 each AA edit requires the negative
  crossing in its row, so only the former applies.
* If d = 2, i = p = 2 and q = 0, each AA edit needs a pair of crossings
  with at least one negative. If neither edited crossing meets x,
  there is at most one such pair. If just one meets x, the sole
  outside crossing must touch x by a positive OO chord. Reverse both
  AA edits and the negative crossing at x. The outside triangle keeps
  its negative crossing and positive chord, and this saves a positive.
  Thus both negatives meet x.
* If d = 2, i = p = q = 1, the positive AA edit requires the negative
  crossing at x and a retained crossing. Were the other crossing also
  at x, reversing all three edits would save a positive. Hence the
  other crossing is outside x and needs a negative OO chord to x as
  its only possible uniquely positive witness uses the x-row. This
  gives two negative edits at x.
* If d = i = 2, p = 0 and q = 1, both negative AA edits require the
  positive crossing. Outside x it could serve only one pair. Thus
  it meets x. The negative crossing either meets x too or requires
  a chord to x, supplying a second incident edit.
* Finally take i = 0 and 2q > d, with d ≤ 4. Without an incident
  edit at x, every triangle touching an edited crossing uses two
  edited crossings. Their conflict graph from Edits is triangle-free,
  hence bipartite on at most four positions. Making a smaller side
  positive gives a cheaper signing with all OO signs fixed.
