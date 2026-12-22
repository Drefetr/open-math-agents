# Seven and eight labels with two internal bare edges

Use the hypotheses and notation of [Seven](Seven.md), now allowing B ≤ 2.
For a safe exterior set of seven labels there are at least **14** contacts
into C. For eight labels the bound is **17**. These include marked contacts.

## Proof

Use the selection and restoration procedure of [Seven](Seven.md).
For s labels let h = 13−s. Write w for the contact count, z for the number
of missed positions in C, and m for the total number of private marked
positions moved to the missed set. Thus n = z+m is the size of the base
Z. The number of private positions is at least 2(25−z)−w.

Write b for the number of bare edges within Z. To use the group tests,
discard **one position** outside Z at an end of each further bare edge
meeting a group. This costs at most 2−b positions. As in Seven, at m = 0
all private positions are usable before these discards. At m = 1 all but
the moved position are usable. Indeed every remaining marked private
contact has the same owner and sees the moved position, so those
remaining positions are independent by K₄-freeness.

The table bounds the total size of usable groups after the discards.
Each base has safe cap h. A dash means that such a base is impossible.

| Labels | n | b = 0 | b = 1 | b = 2 |
|---:|---:|---:|---:|---:|
| 7 | 12 | 7 | 10 | 10 |
| 7 | ≥13 | – | – | – |
| 8 | 9 | 10 | 11 | 14 |
| 8 | 10 | – | 8 | – |
| 8 | ≥11 | – | – | – |

For seven labels and b = 0 use Seven. For b = 1 use its base size bound
and the additional size tests below. For eight labels and b ≤ 1 use the
base and group checks of
[RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md).
Those checks concern the base, groups, local degree bound and safe
restoration property. Any extra bare edge outside the surviving positions
has no effect on those hypotheses. The elementary degree bound in
RestoreOne applies irrespective of B. The other entries follow from
[TwoBare.cpp](TwoBare.cpp) as detailed below.

With seven labels and w ≤ 13 we have z ≥ 12. The table forces z = n = 12
and m = 0. There are at least 13 private positions and at least 11 remain,
exceeding every entry.

With eight labels and w ≤ 16 we have z ≥ 9. At z = 9 there are at least
16 private positions. With no moves, at least 14+b remain, contradicting
the n = 9 row in each column. One move leaves at least 13 after discards,
too many at n = 10. At z = 10 no move is possible and at least 14 private
positions leave at least 12 after discards. This proves both bounds.
The eight-label argument leaves the case w = 17 open.

## Additional finite tests

For h = 5 take target order 9, and for h = 6 take target order 12.
Generate all bases with one bare edge on positions 0 and 1 up through
the target order by the maximum-degree deletion method in Seven.
Use h as the safe cap. To cover every base with **two** bare edges,
delete a vertex incident with exactly one of those edges. Such a vertex
exists both for two disjoint edges and for a path. The remaining base
has one bare edge. Reverse the deletion at each generated base of order
target minus one and target.

The new vertex must have a safe neighbourhood X in the old base. The
endpoint of its bare edge must be isolated in X. It must also belong
to every old safe h-set meeting X independently, since otherwise that
set extends by the new vertex. Try every such endpoint. No extension
of order target plus one survives. A larger base could be restricted
to that order while preserving both edges, so these are also impossible.

At the target order test every two-edge extension, and for h = 6 also
each one-edge base. The tests of Seven apply directly. Replace the safe
six in the one-pair test by a safe h-set, the safe five in the triple and
two-pair tests by a safe (h−1)-set, and the upper bound six in the
neighbour count by h. Every pair of a triple must pass the one-pair
test. All the local degree and total mask budget tests are unchanged.

No triple survives. For seven labels no four pairs from distinct groups
survive, so the total is at most 7+3. For eight labels no seven pairs
survive, giving 8+6. Repeated extensions need no deduplication. The
two base counts in [TwoBare.txt](TwoBare.txt) refer to the one-edge
parents of orders target minus one and target. The first prefix count
is the number of target bases tested, with repetitions.

    g++ -std=c++17 -O3 TwoBare.cpp -o /tmp/TwoBare
    /tmp/TwoBare | diff -u TwoBare.txt -

This argument and finite check are outside Lean.
