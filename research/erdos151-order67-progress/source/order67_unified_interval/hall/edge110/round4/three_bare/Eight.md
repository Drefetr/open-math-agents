# Equality for a safe exterior eight with three bare edges

Work under the order-67 assumptions of [edge110](../../README.md).
The active set A has 25 vertices, minimum internal marked degree eight
and three internal bare edges. Assume the induced marked excess e is
at most 22. Use the induced degree bounds in
[Local](../../../../critical_transfer/round3/Local.md).

**Result.** Every safe exterior eight has at least 17 contacts in A.
If equality holds, the contacts are bare and have seventeen distinct
endpoints in A. Each label of the eight has a contact whose endpoint
is incident to no bare edge within A. In particular any safe eight
containing a zero-contact label costs at least 18.

Let F be the eight untouched vertices in the equality case, b the
number of internal bare edges in F. The other 3−b bare edges share
no endpoint outside F. At b=3 the contact counts must be seven twos
and one three.

## Corrected historical search

Use the private-group arguments of
[RestoreExtra](../../../../inactive_recurrence/round3/RestoreExtra.md).
[EightAudit.sh](EightAudit.sh) replays Restore67.cpp, Bare7.cpp and
RestoreExtra.cpp in that directory with a correction to their
cost pruning. Suppose r pairs remain, in nondecreasing cost order.
After choosing a pair of cost c, a candidate of cost q for **any**
of the r−1 subsequent places requires at least q+(r−2)c of remaining
budget. Charging (r−1)q instead is justified only if the candidate is
next. Applying the latter bound to the entire list could remove more
expensive late pairs in a valid solution. The script substitutes
the former test. The corrected searches visit more nodes but still
reach no solutions, as recorded in [EightAudit.txt](EightAudit.txt).
The original lower bound of 17 therefore applies.

## Seventeen distinct bare contacts

Let z count untouched vertices and P count private positions in A,
meaning those seeing just one of the eight labels. At cost 17,
z≥8 and P≥33−2z. As in RestoreExtra, add a maximum independent
subset of private marked contacts at each label to the untouched set,
temporarily calling the resulting set F. Write m for the total added,
n=z+m and b for its bare-edge count. There is no crossing triangle
or bare edge between F and the eight. Consequently F has safe cap five.

Discard at most 3−b remaining private positions to cover every bare
edge among F and these positions outside the b in F. Use independent
groups, one per label. For m=0 use all retained positions as they
have bare contacts. For m=1 all unchosen private marked contacts
have the moved vertex's label and are adjacent to it. They are
independent by K₄-freeness. Each bare contact is isolated within
its own group. For m=2 use only the private bare contacts. At most
five private marked contacts are lost in total by R(3,3)=6 on the
disjoint union of the within-label marked groups.

The imported table for the maximum total usable group size at n=9
is (10,11,13,15) for b=0,1,2,3 respectively. The order-nine run in
[Eight.cpp](Eight.cpp) reduces the last entry to 14. At n=10 only
b=1 or 3 is possible with caps 8 and 9 respectively. No n≥11 occurs.

* At n=9, m≤1 and at least 12+b positions remain, exceeding every cap.
* At n=10, for m=0,1,2 respectively at least 10+b, 11+b, 9+b remain.
  Each exceeds its cap.

Thus z=8 and m=0. All 17 contacts are private and bare.

## Deletions and the contact counts

For the retained private groups G use the sum of (|G|−1)₊ over
the eight labels, calling this sum the excess of the groups. At
b=0,1,2 it is at most 6+b. For b=2 this is the actual target-nine
exclusion in the corrected RestoreExtra search. For b=0,1 use the
target-(7+b) exclusion by Profiles.cpp and Cross.py in
[Saturation](../../../edge111/Saturation/README.md). These latter
tests apply to **any** such retained subsystem. Their bare edge
count is b on F, they require no other bare edges within the tested
subsystem, and the sum of positive induced excesses above eight is
at most e+2b≤22+2b. Indeed a vertex has at least eight marked edges
in A and its partial degree is at most its marked degree there plus
its bare degree within the subsystem.

Every choice of at most 3−b private endpoints covering the other
bare edges leaves at least 14+b positions. Hence the excess is at
least 6+b, forcing exactly 3−b deletions and all eight groups nonempty.
Two of these edges cannot share a private endpoint, since deleting
that endpoint would save a deletion. No label can have all its private
positions incident with bare edges in A. If it did, delete all those
positions, which cover distinct edges by independence within the label,
and complete the cover by deleting one private endpoint per remaining
edge. This would empty that group.

At b=3, the order-eight run excludes groups of four or more. It
also excludes excess nine attained using at least two triples.
Indeed, if at least two triples occur, first retain these, then
trim the other groups to contribute exactly five more excess units.
There are enough since 17 positions have excess at least nine.
Consequently at most one triple occurs. Seventeen positions in
eight groups now force seven pairs and one triple.

## Finite tests

Eight.cpp specializes RestoreExtra.cpp to the four shapes of the
three bare edges. The shapes are a star, a path of three edges, a
two-edge path and a separate edge, or a matching. Enumerate all
additional edges among their endpoints, then extend by reversing
maximum-degree deletion among the other vertices. Neighbourhoods
must be safe and a safe five cannot extend. Isomorphism pruning
checks a permutation preserving adjacency and the bare pairs.

A group member has a safe neighbourhood mask in F. Among t≥2 members
of one group, no safe (7−t)-set in F can meet every mask independently.
Otherwise remove their label and obtain a safe fourteen. This test
rules out groups of four. For t≥4 members of two groups using both,
each safe (8−t)-set meeting every mask independently must hit an
eligible mask intersection across the groups. Dropping both labels
otherwise gives fourteen. A triangle requires a cross edge and a
common neighbour in that set. K₄-freeness requires the intersection
of the two full masks to be independent.

Use the degree budget of
[RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md).
At every base vertex its base degree plus the number of mask hits
beyond the first per group is at most five, by taking its neighbours
and all labels except those contributing neighbours. Its induced
degree is at most twelve. For partial degrees d≥8 also bound the
sum of positive partial neighbour excesses over eight by
14,13,12,10,4 respectively at d=8,…,12. This follows by monotonicity
from Local. The computed initial budget considers all sets of final
degree-twelve vertices, as in RestoreOne.

At n=9 an excess of at least seven can be trimmed to seven. At n=8
test excess nine using at least two triples. Try all decompositions
into triples and pairs fitting eight groups with those constraints.
Allow repetitions and sort by cost within each group size. The pair
suffix bound is the corrected one above. Before finding the first
eligible pair the cost of the current candidate bounds all later
costs, so an additional break is valid there. The final columns in
[Eight.txt](Eight.txt) count visits by outstanding excess down to
zero. No search reaches zero.

Run from this directory with assertions enabled.

```bash
set -eo pipefail
bash EightAudit.sh | diff -u EightAudit.txt -
g++ -O3 -std=c++17 Eight.cpp -o Eight
./Eight | diff -u Eight.txt -
```
