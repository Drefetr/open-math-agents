# A vertex of degree at least ten at small orders

Let Q be a minimal witness of order n between 25 and 28 and degree
excess 16. **Its maximum degree must be at least ten.** This is
complementary to the order-31 result in [MaxNine31.md](MaxNine31.md).

Suppose instead that there are n−16 eights and sixteen nines.
Use the post-recolouring path test of [No14.md](No14.md) with excess
16. As in [Corners31.md](Corners31.md), the two-end test gives
codegree at most four. There is no K₃,₃,₃. Each of its positions is a
nine by the eight-link cut argument. In its link put the other two
base triples opposite. Each of the three extras sees at most one
side, so may be put opposite its attachments. If the extras can split
between the two sides this leaves at most one uncut edge, impossible.
Thus all are forced to the same side, each with an attachment to the
same base triple. They must induce a path to leave two uncut edges.
Its middle must have two attachments or switching it would leave at
most one uncut edge. This requires at least four attachments into a
base triple. Some base position now has link degree at least five,
a contradiction.

Consequently [Path18.md](../../critical_transfer/Path18.md) applies
and each failing prescription on a path retains at least 19 vertices.
Excluding the deleted centre, at most n−20 other vertices can be
omitted. Use the common upper bound seven for n from 25 to 27, and
eight for n=28. All the requirements of No14's path test apply with
f empty. The bound on the excess available in the nonneighbours
becomes 16−(d−8)−|m|.

## Prices

Use the mixed-price slack s of No14. At omission limit eight,
every remaining nine has s≥176. At limit seven use a price at each
corner of a triangle. The record is the centre bit (0 for eight,
1 for nine) followed by its two incident edge descriptions in sorted
order. Each description consists of the opposite bit and the edge
label (codegree, number of common nines). The last entry of each row
in HighDegree.json gives the price for the preceding record, with
price zero on other records.

Let C be the sum of corner prices centred at a vertex. The local
checks at limit seven give s≥1448+C at an eight and s≥−497+C at
a nine. Match all triples of available corners on their endpoint
bits and edge labels. The three prices total at least zero in
each triangle.

Run `python3 -B HighDegree.py` with GCC and assertions enabled.
This regenerates the links and markings applying the original
triangle, pair and two-end filters and then both omission tests.
All price checks use integers. The lower budgets exceed the upper
bound 1524·16−760n−312 of [Strict25.md](Strict25.md) in every case.

| n | Lower bound on total slack | Upper bound |
|---|---:|---:|
| 25 | 5080 | 5072 |
| 26 | 6528 | 4312 |
| 27 | 7976 | 3552 |
| 28 | 2816 | 2792 |
