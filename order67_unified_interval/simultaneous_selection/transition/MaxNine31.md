# A sharper slack bound at high degrees

Use the degree, triangle and mixed-price notation of [No14.md](No14.md).
In any single witness of order at least 25, every vertex of degree ten
or more has slack **at least 513**. This assertion concerns only the
critical witness, with maximum degree at most thirteen.

In particular at order 31 and excess 16, [Strict25.md](Strict25.md)
bounds total slack by 1524·16−760·31−312=512. The only degree population
is therefore **15 eights and 16 nines**. At 30 and 29 vertices with
the same excess there are at most two and three positions respectively
of degree at least ten. The analogous limits at excess 14 are superseded
by the exclusion in No14.md.

## Degrees eleven to thirteen

Write t for link edges and q for heavy positions. Use the old upper
bound for t and the bound 276 for each mixed price. At twelve
and thirteen the lower slack bounds 7208−104·31−276·12 and
8888−104·37−276·13 both exceed 512. At eleven the ceiling for 104t
plus incident prices is 5528. Suppose slack is at most 512.

* With q≥3 use t≤26. This gives slack at least 616.
* With q=2, values t≤24 give slack at least 548. Every light position
  has link degree at most four. Every other position has degree at
  most seven, since the link has no independent set of size eight.
  Indeed an independent eight leaves only three positions. If they
  induce at most one edge use that cut. Otherwise they form a path.
  Each member of the eight sees at most one side of the path by
  triangle freeness, so the path bipartition extends. Thus t≤25.
  Equality requires both heavy degrees seven. At least twelve
  incidences from heavy to light reduce the total price by at least
  12·22, by the table at codegree four. This gives slack at least 708.
* With q=1 let r be the degree of the heavy position. If t≥23 then
  r≥6. Its r neighbours are independent. All remaining link edges
  meet one of the other 10−r light positions, so t≤r+4(10−r)≤22.
  Each of the at least two neighbours of the heavy position has
  price at most 254. Thus slack is at least 5528−104·22−276·10+44=524.
* With q=0, t≤22. Each missing degree unit below four loses at
  least 66 from the price bound 276. For t≤20 this gives slack
  at least 5528−104·20−276·11+4·66=676. At t=21 a position of
  degree two gives slack 5528−104·21−276·10−70=514. Thus the
  only candidate degree lists are eleven fours or two threes
  followed by nine fours.

## Local replay

Run `python3 -B MaxNine31.py` with GCC and assertions enabled.
For these two eleven-position lists, process vertices in order, choosing
all later neighbours to complete the degree. Enforce spare degrees
and forbid pairs with a common earlier neighbour. Check later positions
can still reach their targets. Within consecutive equal-degree positions
with identical earlier columns take neighbours first. This retains the
lexicographically greatest upper-triangle word in each class, since
interchanging the two positions would otherwise improve the word.
The isomorphism check verifies every adjacency when extending a partial
bijection. Test all cuts up to complementation, retaining only links
with at least two uncut edges in every cut.

At ten use the original TenPrice enumeration. Test every marking with
slack in 173 to 512 inclusive, since No14.md has excluded smaller
values. Use the same twin symmetry as there on links with twenty edges.

At both orders apply the triangle and pair recolouring tests of
TenPrice.md with light endpoints. Their arguments require only the
enumeration of each centre's own link and the seven possible light
links. These tests exclude all remaining cases.
