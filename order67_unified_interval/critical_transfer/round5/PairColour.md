# Recolouring an eight and a nine at a nine

Use the individual order-26 witness Q and the small-link inputs of
[Links.cpp](Links.cpp). Light means degree eight, heavy means degree
at least nine, large means degree at least ten, all in Q. This
computer-assisted argument filters the rows at M = 113, 114, 115. In
particular **a nine with no large neighbour has at most three light
neighbours** at each of these sizes. The same rows give at most one
light neighbour at an eight with no large neighbour. Thus at M = 113
the population of eight eights and eighteen nines is impossible.
The number of edges between the classes would be at least 8·7 = 56
and at most 18·3 = 54.

## The local recolouring

At a nine v take any good colouring of Q−v. Its word on the edges of
the link of v blocks every assignment to the spokes of v, since Q
is noncolourable. Start with all blocked words. Use the pair method
of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md),
here on a light x adjacent to a nine y in the link. In Q write

* A for the common neighbours of v,x other than y,
* B for those of x,y other than v,
* C for those of v,y other than x.

The three groups are disjoint by K₄-freeness. Freeze all edges of Q−v
outside the two stars at x and y. At x consider all legal assignments
on its remaining spokes except xy, testing each triangle with just x
from the pair. Project each assignment to the groups A,B in order.
This gives a nonempty family F of binary strings. At y do the same in
order C,B to obtain G. The original assignments supply a designated
full string in each family.

Choose any word from F and one from G. Their lifts can be chosen
independently. The only further constraints involve xy, and a colour
is legal for xy precisely when no B position has both spokes of that
colour. Each legal choice yields a new good colouring of Q−v. The
changes to the link word are confined to the positions xy, xA, yC.
Write Z for the set of patterns on these positions so obtained.

## Finite test

[PairColour.py](PairColour.py) regenerates an outer list of the two
families. Use the link shapes in the input orientations, with a pool
for M = 113 and a shared pool for 114 and 115. Sharing only adds
possibilities. At an eight try every ordered adjacent pair of positions
representing v,y, both heavy. At a nine try every ordered adjacent pair
representing v,x, heavy and light respectively. Exclude positions
required to be large by the seed, since all three corners have degree
at most nine. Other large labels in the opposite rows may be ignored.

For each placement colour every link edge remaining after deleting
these two positions in both possible ways, independently. For each
such colouring, begin with all spoke strings on the remaining positions
and forbid both endpoints of any edge from having its colour. Project
the surviving strings to the two groups. Discard empty families. Within
each group order the light positions before the heavy ones, allowing
every permutation within each class. Group indices are the size and
number of heavy members. Require agreement on both indices in A,C
with the root and in B between the two endpoints.

For **each full designated string** retain the inclusion-minimal families
containing it. In particular the designated B bits are preserved. In an
actual colouring each of F and G can be shrunk to one such family while
retaining the original two strings. The resulting Z is contained in
the actual Z and still includes the original pattern, with its original
colour on xy. This is sufficient despite trying different frozen
colourings and different opposite orientations in different tests.

Within the current list of blocked words, group words agreeing outside
xy, xA, yC. In each group retain the union of the possible Z contained
in the group's pattern set. By induction no actual word is lost. All
recolourings of an actual word are themselves actual, so even the
shrunk Z just constructed lies entirely in the current group. Repeat
over every mixed pair until stable. An empty list excludes the row.

The code uses integer bit sets. Colour zero is the prescribed colour.
In a projected string the first group uses the low bits, then comes B.
A family has bit s set for each projected string s. At v the pattern
index has the xy colour as low bit, then the A bits, then C. A Z mask
has the corresponding pattern bits set. The function `combine` first
tabulates, for each right B string, the legal xy colours paired with
each left A string. It then shifts by the right C string and takes
unions. The inverted index in `options` tests containment by removing
all Z containing an absent pattern.

## Forced paths and output

For two incident link edges, if no remaining word makes both zero,
then Q−v fails the common prescription on that path. Apply
[Path26](Path26.md). Every light position outside the path must be
omitted in a smallest induced failure, having lost v. At M = 113 none
can be omitted. At 114 and 115 at most one can be omitted. If this is
a light x, each nine outside the path adjacent to x in the link has
lost both x and v. That would require a second omission, impossible.
No other new path constraints are needed here. Only large positions
incident with a light affect the test at v. Exactly these can enter
a tested mixed pair or such a second omission.

Run from `order67_unified_interval` after producing `seeds` with the
[seed generator](../round3/Seeds.py) and `oriented` with Links.cpp.

```sh
python3 -B critical_transfer/round5/PairColour.py "$work/seeds" "$work/oriented" \
    "$work/pairsmall" "$work/pairoriented"
```

| M | Input orientations | Retained orientations | Input signatures | Retained signatures |
|---:|---:|---:|---:|---:|
| 113 | 70727 | 54044 | 20570 | 15453 |
| 114 | 91385 | 84330 | 28231 | 25845 |
| 115 | 92446 | 85391 | 28541 | 26155 |

The orientation key is (M, zero-based seed ID, large-position mask).
The signature key is (M, root degree, sorted incidence labels) using
the same labels as Links.cpp. A signature is kept if any of its
orientations survives. The script outputs just these three layers.
Use the original rows elsewhere. This step makes no claim of
realisability or of a direct record deletion. Its replay uses integer
arithmetic and assertions. The argument has no new Lean formalisation.
