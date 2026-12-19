# Matching colour sets at opposite ends of a critical edge

**Claim.** A K₄-free edge-minimal obstruction Q to colouring edges red
and blue without a monochromatic triangle, with degrees between 8 and
13, cannot have order 31 and degree excess 16 over eight.

The argument concerns a single minimal witness. At original H = 33
all witnesses span A by [RoundTwo](../transition/RoundTwo.md).
Their excesses are at least 16 and at most the critical union excess E.
Thus a = 31, E = 16 is impossible, even if the ambient induced marked
excess e₀ is larger. This reason alone eliminates all signing choices for
such a critical union. The same conclusion on (a,E) holds
at other high counts under the order and cut inputs of
[No14](../transition/No14.md). At order 31 a nonspanning witness
would cost at least 16 + 8 in the union, so E = 16 forces a spanning
witness there as well.

In the Hall baseline alone this removes 65 reduced states in three
groups and 366 records. Filter [Latest](../../integration/Latest.csv.gz)
on a = 31 and E = 16. The (states, records) counts at H = 34, 35, 36
are (13,38), (23,116), (29,212). No Hall e cap applies at a = 31.
This projection can overlap other cuts and is separate from the
original-33 route join.

## Imported bounds

[MaxNine31](../transition/MaxNine31.md) gives fifteen eights and
sixteen nines. In the mixed pricing of
[TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
the vertex slacks s are nonnegative. Their sum is at most 512 by
[Strict25](../transition/Strict25.md). Each edge has codegree two
to four by the endpoint test in [Corners31](../transition/Corners31.md).
A vertex link is one of the seven eight-links or 61 nine-links.
The marking indicates which positions are nines. Write the label of
an edge as (p,j), the codegree and number of common nines.

Start with the local marking tests of Corners31, increasing its budget
from 200 to 512. At v let D be the set of words on its link edges still
allowed after the triangle, pair recolouring and opposite endpoint
tests. It includes the restriction of every good colouring of Q minus v.
It is nonempty for an actual vertex by minimality.

## Two rounds of local slack tests

On a directed edge xy, match the endpoint degrees and label. Match the
p common positions by degree. At each z among them require a candidate
marking centred at z with the corresponding labels of zx and zy on
adjacent positions of the specified degrees. Its slack plus the
opposite endpoint's slack cannot exceed 512. Take the minimum possible
opposite slack under these tests. The sum of these minima over
neighbours of x, plus the slack at x, cannot exceed 512 either. In
`sieve`, grouping candidates by the data used here and retaining the
smallest slack in a group only relaxes this test.

## A new two-sided recolouring test

Fix an edge xy. For a candidate marking at x and the position y,
group D at x by the values on link edges avoiding y. Fix one group.
Write Z for the common neighbours of x and y.

* Gₓ is the set of strings on yZ occurring in this group.
* Fₓ is the set of strings on xZ obtained by assigning all spokes at x
  except xy subject to the fixed link edges avoiding y. Every triangle
  at x avoiding y must have both colours.

In particular Gₓ consists of colours **at y**, whereas Fₓ consists of
colours **at x**. The latter can be empty. Interchange x and y for the
definitions at the other end.

Suppose a word in this group is the restriction of a good colouring
of Q minus x. Freeze all edges avoiding both x and y. If Fₓ is empty
make no deduction. Otherwise restoring x without y gives a good
colouring of Q minus y for every choice represented by Fₓ. All these
choices leave the same fixed edges in the link at y avoiding x. They
therefore lie in one opposite group, and Fₓ is contained in Gᵧ.
Similarly every choice represented by Fᵧ gives a good colouring of Q
minus x with the same initial group. Moreover the original string on
yZ belongs to Fᵧ because the original spokes at y were legal. Thus

    Fₓ ⊆ Gᵧ,    Fᵧ ⊆ Gₓ,    original string ∈ Fᵧ.

Only nonempty Fᵧ can supply support. Try every opposite marking and
every permutation of Z preserving the degree bits. One supported
opposite group per word and position suffices. Simultaneously remove
unsupported words, then repeat TenPrice's pair recolouring to stability
inside each marking. Drop markings with no word left. Induction
preserves all actual words. Three rounds suffice here.

The implementation in [Stars.py](Stars.py) represents families as masks
with bit i denoting binary string i. In `blocks`, project by disjoining
the two slices for each forgotten spoke. In `permute`, the output bit
at position j takes the input at order[j] for both the strings and
their degree labels. In `indices`, one bit per opposite group tests
membership in F and G. The support query requires all Fₓ bits in Gᵧ,
forbids any Fᵧ bit outside Gₓ, then returns the union of Fᵧ over the
remaining groups.

## Final triangle prices

Use the exact corner records and matching rule of Corners31 with
[Price.json](Price.json). Unlisted prices are zero. The checker verifies
at each surviving marking that

    1000 s ≥ 106647 + sum of corner prices     at an eight,
    1000 s ≥ −51649 + sum of corner prices     at a nine.

On matching the three corners by degrees and edge labels, any negative
sum fails the projected triangle test of Corners31. Thus the scaled
total slack is at least

    15 · 106647 − 16 · 51649 = 773321 > 512000.

This contradicts the upper bound and proves the claim under the cited
project inputs. No optimization package is required for verification.

## Reproduction

Run `python3 -B Stars.py` in this directory with Python 3.10+, asserts
enabled and a C++17 compiler available as g++. The initial 2,596
labelled markings decrease to 1,041 and 1,028 in the local slack tests.
The three two-sided rounds give the following counts.

| Round | Markings | Words across markings |
|---:|---:|---:|
|0|1,028|177,856|
|1|1,020|138,704|
|2|1,020|137,744|
|3|980|131,004|

The final price check rejects 3,414 negative corner triples. The graph
argument and these finite enumerations are outside Lean.
