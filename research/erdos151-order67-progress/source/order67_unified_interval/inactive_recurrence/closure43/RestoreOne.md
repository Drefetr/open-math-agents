# Restoring a safe eight in the presence of one internal bare edge

**Theorem.** In the order-67 host let A be any 25-set with internal minimum degree at least eight and at most one ambient bare edge inside A. Every safe eight-set Y outside A has at least **18** contacts with A. Both bare and marked edges count. At equality there are two possibilities.

- Eighteen distinct positions reached by bare contacts.
- Seventeen distinct positions reached, with sixteen private bare contacts and one position meeting two labels. This requires the internal bare edge.

Here a label means a member of Y. A private position is a vertex of A seeing exactly one label. The result uses no historical graph catalogue, colouring or excess bound.

## Local degree bound

Write d(x) for the internal degree of a vertex of A. Every neighbourhood is safe, so the total degree is at most thirteen. The internal neighbourhood S of x has size d(x). Each anchor in S meets at most five of the 42 exterior vertices. If d(x) = 13 every exterior vertex meets S, and every singleton contact is bare, since otherwise we could adjoin the vertex to S. Two bare singleton contacts with the same anchor could replace it, since their endpoints are nonadjacent. Thus at most thirteen singleton contacts are possible. We would need at least 84−13 = 71 incidences but have at most 65.

Suppose d(x) = 12. Count the exterior vertices meeting S, say c, with l marked singletons and P bare singletons. For each anchor choose a maximum independent subset of its marked singletons in the host, in total j vertices. If f anchors have five marked singletons then l ≤ 2j+f. Indeed each of these groups is triangle-free on at most five vertices, with a nonadjacent pair whenever its size is at least three. Also P ≤ 24−2f. A group of three bare singletons could replace its anchor, and anchors with five marked singletons have no room for bare ones.

Among the unreached positions and the j choices no pair can be safe, since it would extend S. No three vertices are pairwise joined by bare edges. Thus 42−c+j ≤ 2, and at least

    2c−l−P ≥ 2(c−j)−24 ≥ 56

contacts are needed from S into the exterior. At most Σ_{v in S}(13−d(v)) are possible. Consequently

    d(x) ≤ 12,    d(x) = 12 implies Σ_{v in S}(d(v)−8) ≤ 4.      (1)

## Private groups

Take Z to consist of the z unreached positions of A, plus a maximum independent set of private marked contacts at each label. Write m for the number added, n = z+m and b for the number of ambient bare edges within Z. No bare edge or triangle straddles Z and Y. We may restore private vertices from outside Z by removing their own labels. This preserves the same property across the two sides.

Use groups of these vertices, one independent group for each label. Discard at most 1−b group members to avoid any bare edge between groups or from a group to Z. With no internal bare edge no discard is needed. Write P' for the total retained. The computation proves the following necessary upper bounds.

| n | b = 0 | b = 1 |
|---:|---:|---:|
| 8 | 15 | 16 |
| 9 | 10 | 11 |
| 10 | impossible | 8 |
| ≥11 | impossible | impossible |

Let w be the contact count and P the number of private vertices before moves. Then z ≥ 25−w and P ≥ 2(25−z)−w. Before the possible one-member discard the following lower bounds on usable private vertices apply.

- If m = 0 all P private contacts are bare.
- If m = 1 we can use all P−1 others. The remaining marked private contacts have the same label as the moved vertex and are adjacent to it. They are independent by K₄-freeness. Bare private contacts have no adjacency within their label group.
- If m = 2 at most five private contacts are marked, since one triangle-free group with independence number two has order at most five, and two groups with independence number one have total order at most four. Use the P−5 or more bare contacts.
- If m = 3 at most eight are marked. A triangle-free graph on nine vertices has an independent four. Indeed otherwise every degree is at most three, and some degree is at most two by parity. Six nonneighbours then supply an independent triple by R(3,3) = 6. Separate groups with independence numbers summing to three have at most 5+2 or 2+2+2 members.

For w ≤ 17 we have z ≥ 8. For z = 8,9,10 the respective lower bounds on P are 17,15,13. At m = 0 all exceed the corresponding table cap even after the allowed discard. At m = 1 or 2 apply the same comparison at n = z+m using P−1 or P−5 before discard. Larger n are impossible. This proves the contact floor.

For w = 18 the cases z ≥ 9 again fail. At z = 8 we have P ≥ 16. Any move fails the same table. With no internal bare edge even zero moves fail. At z = 7 all eighteen reached vertices are private, and m = 1,2,3 would respectively give at least 17,13,10 usable before discard at n = 8,9,10. Thus m = 0 and all contacts are bare.

## Finite replay

Compile RestoreOne.cpp with C++17 and assertions enabled, then compare stdout with RestoreOne.txt. The code enumerates every required base F on Z by the maximum-degree deletion method of EightBare.md, fixing the endpoints of its possible bare edge. It tests only against a safe six in F and K₄-freeness together with the prohibition on common neighbours of bare endpoints. Explicit isomorphism tests preserve the bare pair. The base counts at n = 8,9,10 are 75,3,0 for b = 0 and 1348,109,1 for b = 1. No base reaches n = 10+b.

Each group member has a safe neighbourhood mask in F. For any t ≥ 2 members of one group, reject if there is a safe (7−t)-set of F meeting each of their masks independently. Such a set and these members would be safe after dropping just one label. Enumerating with repetition rules out groups of four at n = 8, of three at n = 9 and of two at n = 10. The replay output gives the number of mask multisets and bases permitting them for each size 2,3,4.

For t ≥ 4 members from two groups using at least one from each, consider a safe (8−t)-set of F meeting their masks independently. Dropping both labels shows that a triangle is required. It must consist of one cross edge and a common neighbour in this set. Endpoints of a possible cross edge must have independent mask intersection by K₄-freeness. The union of these eligible intersections must therefore meet each such set.

At each vertex v of F the number of neighbours in F plus all mask occurrences is bounded by twelve. Count instead each group's occurrences h as max(0,h−1) to obtain an upper bound of five. Indeed take the neighbours of v within F and among the selected groups, then retain all labels except those contributing a neighbour. The resulting safe set has size eight plus this latter count. Also apply (1) to any partial degree reaching twelve, lower bounding each neighbour's excess by the positive part of its partial degree minus eight.

The initial sum of degree capacities in F is sharpened by considering every possible set X of vertices there of internal degree twelve. Start with total upper bound 11n+|X|. At each x in X put a equal to the number of neighbours in X. By (1), a ≤ 1 and the total bound can be lowered by at least 3 deg_F(x)+a−4, the excess of the initial neighbour allowances over their joint limit. Use the largest such saving or zero, then maximise the resulting bound over X. Subtract the degrees in F to obtain the available budget for mask sizes.

To exceed the table limit L at least L+1−8 units of group size beyond the first member per label are required. Select subgroups contributing exactly this target using triples worth two and pairs worth one, ignoring singletons. The checker tries each decomposition fitting eight labels, choosing triples then pairs in nondecreasing cost within each size. Equal masks, repeated groups and all partial choices consistent with the necessary tests are permitted. The cost of each chosen group lower bounds subsequent costs of that size. The cheapest still eligible pair cost lower bounds each remaining pair's cost. The final ten columns count visits by outstanding target from nine down to zero. No path reaches zero.
