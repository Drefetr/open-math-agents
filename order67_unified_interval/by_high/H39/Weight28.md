# Contact floors on 39 exterior vertices

Use the [28-active hypotheses](Hall.md) in the reduced diameter-two host. Let A be all 28 lows, Y the 39 highs, B the number of bare edges inside A, and c the marked crossing count. The internal marked excess is e = 2I − 224 and the ambient degree shortfall on A is u. With all labels inherited, put

    k(y) = |N(y) ∩ A|,   K = Σ k(y) = 140 − e − 2B − u,
    C4 = Σ min(k(y),4),   t = #{y in Y with k(y) ≥ 4}.

Take the comparison F on Y consisting of bare edges and the first colour in a good colouring of inherited marked edges. Thus F is triangle-free, and an independent set in F is safe. This works for mixed as well as pure highs.

## H39-W

The columns for five and six are lower bounds on total contact weights of safe subsets of Y of the indicated sizes. The last three columns lower-bound C4.

| B | Five | Six | t = 0 | t = 1 | t ≥ 2 |
|---|---:|---:|---:|---:|---:|
| 0 | 10 | 15 | 105 | 105 | 106 |
| 1 or 2 | 9 | 14 | 101 | 102 | 103 |
| 3 | 8 | 13 | 99 | 99 | 100 |

The missed positions in A have safe cap eight or seven respectively, since a safe subset there joins the exterior set. With no bare edges their orders are at most 18 and 14 by [Caps](../../pure_neighbourhoods/five/Caps.md) and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md). With at most two bare edges the bounds are 19 and 14. Indeed, in a missed region of order 20 removing two vertices covering the bare edges leaves a bare-free 18-set, impossible by the two-extra-vertices theorem in Caps. At cap seven use [TwoBare](../../active_contacts/round3/TwoBare.md). With three bare edges delete an endpoint of one edge, losing at most one position.

Here is the extra unit at six for B = 0. If the six have only 14 contacts, exactly 14 positions are missed and each contact goes to a different position. Every contact is bare. Otherwise add the endpoint of a marked contact to the missed set. Any triangle-free eight there joins the six safely, contradicting the cap-seven bound on 15 positions. The private endpoints with one common label among the six are independent, since their spokes are bare. One label must have at least three such endpoints.

This contradicts the **no-triple test only** of [SixRestore](../../active_contacts/round3/SixRestore.md). Its hypotheses at this step concern just the missed 14-set Z and three independent private endpoints with a single common label. A triangle-free seven in Z open to two endpoints, or a six open to all three, joins them and the other five labels safely. Open means the neighbours of each added endpoint in the chosen subset are independent. Also, at v in Z with h neighbours among the triple, its degree in Z plus max(0,h−1) is at most seven by adjoining the retained labels to its neighbourhood. The enumeration has 215 base visits, 11,526 possible pairs and no triple. The later four-pair argument for a 25-set, including its degree-sum bound, is unused here.

Consequently for **any bare-free 27-subset of A**, counting only contacts into that subset and keeping the same 39 highs, the floors are 9 and 14. At six, equality at the preliminary bound 13 still supplies 13 private endpoints and hence a triple. No minimum degree hypothesis on the 27-subset is needed.

## Checking the last three columns

Use the histogram of weights 0, 1, 2, 3 and at least 4. At most thirteen vertices cost at most one and at most seventeen cost at most two, by the triangle-free Ramsey bounds for five and six. [Weight28.cpp](Weight28.cpp) applies the [fixed-set recursion](I27.md) to the first four classes with these new floors. The checks through C4 = 106, 102 and 99 respectively cover every possible violation. [Weight28.py](Weight28.py) also reruns an independent specialisation of the earlier weighted search with reverse matching. The following exceptions require additional arguments.

* For B = 0 and C4 ≤ 105, if thirteen vertices cost at most one and the remaining 26 cost at least four, some vertex costs exactly four since K ≤ 122 here (e ≥ 18). It has at most four neighbours among the cheap vertices in F, as its neighbours are independent. There are nine cheap nonneighbours and hence four independent ones, giving five of cost at most eight.
* At B = 0 and C4 = 104 the other exceptional histogram is (0,0,13,26,0). Every possible comparison row at a two has odd degree among the twos. The sum over thirteen twos cannot be odd.
* At B = 3 and C4 = 98 the exception is (0,2,15,22,0). For a root y of cost one, the ambient exterior neighbourhood T passes the local prefix and recursive tests by safety, as in [I27](I27.md). The only row is (0,1,4,0). The positions in A other than the unique contact of y and missed by T must all see that contact by diameter two. They are safe and join T safely. Thus the weight of T is at least 14 + |T|, whereas the row has weight nine.

The floors 101, 102 and 103 also apply to the bare-free 27-subset above. They use only the five and six bounds and the comparison on Y.

If n highs have positive marked degree, all c crossing marked contacts are incident to these n highs. The [mixed cut](Prices.md) gives c ≥ 3n + 2 when n is positive, implying t ≥ 1. At most min(4n,3n+t) of the c contacts can be accommodated in the clipped sum. Hence

    K ≥ C4 + max(0, c − 4n, c − 3n − t).

We make no additional weight cut at B ≥ 4.

## H39-B and the induced ceiling

Above I = 129, the [Hall inequalities](Hall.md), mixed populations and H39-W leave only e = 36, B = 1, c = 0, u = 0 or 1 on the input slice. Let xz be the unique internal bare edge. Deleting either endpoint leaves the bare-free 27-set just considered. Therefore both endpoints have at most K − 101 = 1 − u exterior neighbours. Write d for degree within A counting all edges.

At d = 13 the [private-group bound](../../inactive_recurrence/Coverage.md) requires at least 2·39 − 13 = 65 incidences at the inner neighbours. All must have d = 8. This is impossible at x or z as the other endpoint has d ≥ 9. Thus each of x,z must lose at least one position to exterior edges or ambient degree slack, forcing u = 0, both d = 12 and both exterior counts one.

The inner neighbourhood at each endpoint is a safe 12-set, including its mate. In the private-group bound there are at most two unreached or selected vertices. The mate contributes at most one to the private count including the five-single correction, instead of two. Hence at least 2(39−2) − (11·2+1) = 51 incidences are needed, and the sum of d−8 over the inner neighbourhood is at most 60−51 = 9. The neighbourhoods are disjoint because xz is bare. Total excess e+2B = 38 forces all four remaining vertices to have d = 13.

They send 52 edges to vertices of degree eight. Each such vertex is among the 22 other positions in the two neighbourhoods, and sees x or z. It cannot see three degree-thirteens as well, since 4+3·5 exceeds the degree-eight cap 40−23 = 17 from the same private table. This gives at most 44 edges. The contradiction proves I ≤ 129 on the slice.

The function `pair_bound` in [Weight28.py](Weight28.py) checks this arithmetic in the refinement loop of [Check.py](Check.py). All arguments here are outside Lean.
