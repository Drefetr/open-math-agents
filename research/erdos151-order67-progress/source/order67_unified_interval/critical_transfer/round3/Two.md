# The last four contact histograms at 112 edges

**Claim.** At B = 2 and e ≥ 24 at least 20 exterior vertices have at least three contacts. This contradicts [Bare](Bare.md).

Use the triangle-free exterior comparison F of [the main argument](README.md). Write k for the number of contacts into C, counted in the ambient graph. Their sum K is 125−e−2B−u ≤ 97. Neighbourhoods in F are independent and a vertex with k contacts has degree at most 13−k there.

By [Caps](../../pure_neighbourhoods/five/Caps.md) and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) any independent five in F reaches at least five positions. The missed set has safe cap eight, so deleting up to two bare endpoints leaves at most 18 positions. At six its safe cap is seven and its order at most 15 by the extension bound in Caps. At seven and eight use [TwoBare](TwoBare.md). Thus the minimum contact sums at sizes 5,6,7,8 are 5,10,14,17 respectively.

## Recurrence and extra neighbourhood test

Use the [contact recurrence](../../pure_neighbourhoods/round3/Contact.md) with these floors. Omit k ≥ 4, charging four only when lower bounding K. Let q count the classes 0,1,2,3,4+. At most 27 vertices have k ≤ 2 by the eight floor and R(3,8) ≤ 28.

Keep a histogram of available positions outside the closed neighbourhood of an independent prefix of size t and cost w. Check the prefix floor and accept if adding any subset up to size 8−t respects the floors. For each i through 8−t with enough available positions, take the cheapest R(3,i), using bounds 1,3,6,9,14,18,23,28. The i most expensive in this set must pay enough with the prefix since an independent i exists there.

For each occupied class v take a vertex of minimum degree inside that class. Try all neighbour histograms h in the available set. Require at most half its class as neighbours, since an edge has disjoint endpoint neighbourhoods. Enforce degree at most 13−v and availability. The neighbours are independent, so all their subsets must pass with and without the prefix. Recurse on remaining nonneighbours after appending the chosen vertex to the prefix. A real graph supplies a passing choice in every occupied class.

Run this test on k ≤ 2 and k ≤ 3. Of 43,426 histograms with clipped K ≤ 97 and at most 27 cheap positions, 57 pass. Only four have N = q₃+q₄₊ < 20. Now test the neighbourhood of **each** one-contact vertex. Drop the minimum degree restriction and test its remaining nonneighbours both with and without that vertex as prefix. Denote its counts of neighbours in classes 1,2,3 by h₁,h₂,h₃. The 21 resulting rows in [Two.csv](Two.csv) imply the following.

| q₀ | q₁ | q₂ | q₃ | q₄₊ | Necessary at each one-contact vertex |
|---:|---:|---:|---:|---:|---|
| 0 | 7 | 16 | 18 | 1 | h₁ = 0 or h₁ ≥ 4 |
| 0 | 7 | 16 | 19 | 0 | h₁ = 0 or h₁ ≥ 4 |
| 0 | 6 | 17 | 19 | 0 | h₁ = 0 or both h₁ ≥ 3 and h₂ ≤ 2 |
| 0 | 5 | 19 | 18 | 0 | (h₁,h₂,h₃) = (2,4,0) |

## Using the same graph at every vertex

Call vertices with one, two or three contacts ones, twos or threes respectively. In the first two rows any edge among the seven ones needs disjoint neighbourhoods of size at least four there, which is impossible. Six independent ones violate the six floor.

In the third row again some edge must exist among the ones. Its two neighbourhoods there both have size three and cover all six positions. Every one has a one-neighbour, so has at most two two-neighbours. Choose three independent ones in the neighbourhood of one endpoint. They miss at least 17−6 = 11 twos. Six of these already give an independent triple by R(3,3) = 6, making an independent six costing nine.

In the last row count the 5·4 = 20 edges from ones into 19 twos. A two sees two different ones, necessarily nonadjacent in F. This pair misses at least 19−(4+4−1) = 12 twos and all 18 threes. Choose twelve such twos. They have no independent five, since that five and the pair would cost twelve at size seven. In the chosen twelve every vertex has degree at least four. Otherwise nine nonneighbours contain an independent four by R(3,4) ≤ 9, giving the forbidden five. If a chosen vertex saw a three, four of its neighbours in the twelve and that three would be independent. Together with the pair the cost would be thirteen at size seven. Thus all threes miss the twelve. Take any independent four in the twelve and any three to obtain the same contradiction.

[Two.cpp](Two.cpp) counts by contact cost. [AuditTwo.py](AuditTwo.py) independently counts by 3−k and checks every recorded row. Both start from the implementations at 48cb507. The final common-graph argument above is mathematical.
