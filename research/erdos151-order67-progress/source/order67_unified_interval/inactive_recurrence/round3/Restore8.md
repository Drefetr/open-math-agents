# Safe exterior eights at order 25 with no internal bare edge

Let G be a K₄-free graph of order 67 with no safe fourteen. A safe
set contains no ambient bare edge and no triangle. Let A have order 25,
minimum internal degree eight, and no internal edge that is bare in G.

**Every safe eight outside A has at least 19 contacts with A.**
Both marked and bare edges count. At equality at least 17 positions of
A are reached, and every position reached exactly once has a bare
contact. These conclusions require neither a pure exterior nor the
signing reduction.

## Imported facts

Use [RestoreOne](../closure43/RestoreOne.md) with no internal bare edge.
It proves the floor 18, with equality requiring eighteen distinct
positions reached by bare contacts. It also proves that every internal
degree d is at most twelve and that at d(x)=12,

    Σ (d(v)−8) ≤ 4, summed over the internal neighbours v of x.

Call the exterior eight the labels. A private position in A sees
exactly one label. Start F with all positions missed by the labels, and
optionally move into F private marked positions chosen independently
within each label. No triangle or bare edge straddles F and the labels.
Hence F has no triangle-free six. For each label one may keep a group
of private positions outside F, independent within its group. Dropping
any labels allows restoring their groups to F without introducing a
crossing obstruction. The imported bounds on the total kept are 15 at
order eight and 10 at order nine. Order ten or more is impossible.

## A new bound at order seven

**At |F|=7 at most 17 positions can be kept.** This rules out cost
18 immediately. In that case F has order seven and all eighteen
positions are private, with bare contacts. The members of each
label's group are independent since an edge between them would lie
in a triangle with the label.

[Restore8.py](Restore8.py) checks the hash of
[RestoreOne.cpp](../closure43/RestoreOne.cpp), specialises the enumeration
to order seven without a bare pair, and changes the target number of
group members beyond the first in each group to ten. The extra array
entry accommodates that target. Run `python3 -B Restore8.py` with a
C++17 compiler and compare standard output with [Restore8.txt](Restore8.txt).

Here are the tests behind the computation.

* Generate F by adding a vertex of maximum current degree. Reversing
  maximum-degree deletions gives such an ordering for every F. Retain
  K₄-freeness and the triangle-free cap five. Suppress duplicates
  only by explicit isomorphism. There are 170 bases.
* For a kept position its neighbourhood in F is a triangle-free mask.
  A mask misses a set when their intersection is independent. For any
  t≥2 members of one group, no triangle-free (7−t)-set of F may be
  missed by all t masks. Otherwise drop the label and use the other
  seven labels, that set and the t members. The check tries mask
  multisets with repetition, rejecting all groups of four. It retains
  120,139 candidate pairs and 37,626 triples.
* For t≥4 members from two groups using both, a triangle-free (8−t)-set
  missed by every mask must contain a common neighbour of the ends of
  a cross edge. Otherwise these members, the set and the six other
  labels are safe. The two groups together are bipartite, so any
  required triangle must use that cross edge. Its ends have independent
  mask intersection by K₄-freeness. Test that the set meets the union
  of all such eligible intersections.
* For each v in F let h count its neighbours in a particular group.
  Its degree in F plus the sum of max(0,h−1) across groups is at most
  five. Use all the counted neighbours, which lie in a neighbourhood,
  and all labels except those of groups supplying a neighbour. Their
  safe union has size eight plus that expression.
* Bound each partial internal degree by twelve, using the imported
  neighbour-excess bound as soon as twelve is reached. To bound total
  mask size try every possible set X of degree-twelve positions in F.
  Start with degree sum 11|F|+|X|. Each x in X has at most one neighbour
  in X. If it has f neighbours in F and a of these belong to X,
  their initial degree allowances sum to 11f+a and their actual sum is
  at most 8f+4. Subtract the largest single saving max(0,3f+a−4).
  Maximise over X and subtract twice the edge count of F. This is an
  upper bound on the available mask size.

Eighteen kept members among at most eight labels give at least ten
units beyond the first member per nonempty group. Discard or trim
groups to retain exactly ten such units. Ignoring singletons leaves
j triples and 10−2j pairs for j=2,3,4,5. The checker tries these four
choices, in nondecreasing mask cost within each group size, allowing
repetition and retaining compatibility with all earlier groups. The
cheapest eligible cost of each size lower bounds the cost per remaining
group of that size. None of the 680 initial searches reaches zero
remaining units.

## Equality at 19

Let z be the initial number missed and P the private count. At cost
19 we have z≥6 and P≥2(25−z)−19. Let m be the maximum number of
simultaneous moves of private marked positions, taken independently
within each label. Thus z+m≤9. Before moving, the disjoint union of the
marked private groups with edges only within labels is triangle-free
with independence number m. Bare private positions can always be
retained alongside any independent choice in their own group.

* At m=1 every remaining marked private position is in the moved
  position's group and adjacent to it. They are independent by
  K₄-freeness using that label and the moved position. Keep P−1.
* At m=2 there were at most five marked private positions by R(3,3)=6.
  If there were five, at least two of the three remaining after the
  moves can be kept since they cannot form a triangle. If there were
  at most four, at most one further discard is needed. Keep at least P−3.
* At m=3 at most eight were marked by R(3,4)=9. Keep at least P−8.

For z=9 the minimum P is 13, already too many at m=0. At z=8 the
minimum P is 15, ruling out m=1. At z=7 we have P≥17, so m=1 or 2
would leave at least 16 or 14 members at orders eight or nine. At z=6
all nineteen are private, so m=1,2,3 would respectively leave at least
18,16,11 at orders seven, eight, nine. Each exceeds the corresponding
bound. Thus z≤8 and m=0 as claimed.
