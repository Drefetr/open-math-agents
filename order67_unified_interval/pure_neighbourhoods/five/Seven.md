# A stronger alternative when the maximum five has small weight

Use exactly the hypotheses of [Six.md](Six.md). Write Q for the **maximum** weight of an independent five in P. Let B consist of the vertices of weight at least 11, and write s = |B|. Let c and f count weights **exactly** 12 and 13 respectively.

**Theorem.** Either Q ≥ 57 or all the following hold.

* There are seven independent vertices of weight exactly eleven, giving 127 simultaneous residuals in the pure-root application, with smallest ambient-safe cap six.
* f = 0, c ≤ 7, s ≥ 22, and n ≥ 30. In particular X = n+s+c ≤ 2n+7.
* In the application, every twelve extends to an independent five with four elevens. Thus Q = 56 if c > 0, and Q = 55 otherwise. In either case a maximum-weight five with minimum degree at least eleven exists.

The last assertion uses the internal degree cap 12 for vertices of weight 12, automatic for ambient pure degrees.

## Small numerical step

Suppose Q ≤ 56. Fix the counts b,c,f of elevens, twelves and thirteens. Delete tens down to the smallest order compatible with the hypotheses, namely

    n₀ = max(18, b+c+f, 67−b−2c−3f).

The bonus b+2c+3f must be at least 29. [Seven.py](Seven.py) runs the recurrence of Six.md at k = 5, t = 7 on all 14,315 such histograms with n₀ ≤ 43. An independent five there also works in P. The remaining counts by f = 0 through 7 are 140, 2, 2, 5, 10, 15, 15, 5. No larger f survives. The checker verifies the following implications, which remain valid as tens are restored.

* For f = 0, we have s ≥ 20 and n ≥ 30.
* For f > 0, we have s ≥ 15.
* For f = 1 or 2, we have c ≥ 4 and n+s ≥ 58.
* For f = 3 or 4, we have n+2s ≥ 69.

## Excluding thirteens

Every thirteen x has at least s−9 neighbours in B, since nine nonneighbours there would supply an independent four by the elementary Ramsey bound, giving weight at least 57 together with x. Its neighbourhood in B is independent of size at least six. This neighbourhood cannot contain another thirteen or two twelves. Consequently the thirteens are independent and f ≤ 4.

If f is three or four, choose three thirteens. Each has at most 22−s neighbours outside B. At most two vertices outside B can miss all three, since three would supply an independent pair and give total weight at least 59. Hence n−s ≤ 3(22−s)+2, contradicting n+2s ≥ 69.

Suppose now f is one or two. Fix a thirteen x with g neighbours in B. Let R be its s−1−g nonneighbours in B other than itself. Then R contains at least three twelves, since at most one twelve is adjacent to x. Choose two nonadjacent twelves y,z there. At most two neighbours of x in B can miss both y and z, since three such vertices would be independent and give weight 57 with y,z. Also R has independence number at most three. Thus each of y,z has at least max(0,s−7−g) neighbours in R, since six nonneighbours in R would give an independent triple extending that vertex.

The three vertices x,y,z together have at most

    39 − g − (g−2) − 2 max(0,s−7−g) ≤ 55−2s

neighbours outside B, using the uniform degree cap 13. At most two vertices outside B can miss all three, since an independent pair there would give total weight 57. Thus n−s ≤ 57−2s, contrary to n+s ≥ 58.

## Bounding the twelves and selecting seven

Now f = 0, s ≥ 20 and n ≥ 30. Let C be the c twelves. For any nonadjacent x,y in C,

    |N_B(x) ∪ N_B(y)| ≥ s−7,

since six common nonneighbours in B outside the pair would supply an independent triple of weight at least 33. Each vertex with two C neighbours has degree at most four in B, since its B neighbourhood is independent. By the display any two such vertices of C are adjacent. Consequently C induces a forest, as a cycle would give at least three pairwise adjacent vertices. Its independence number is at most four, hence c ≤ 8 by bipartiteness.

If c = 8 there is a perfect matching in C by Hall's theorem, since a deficient subset of one side together with the opposite vertices outside its neighbourhood would give an independent five. At most one additional edge is possible, since any two vertices with degree at least two in C are adjacent and there are at most two of them. With four disjoint edges, any vertex of P outside C can be extended by choosing one nonneighbour on each edge. With a four-vertex path and two disjoint edges, choose a vertex outside C missing a specified leaf, possible since n−8 > 13. Take that leaf, one nonneighbour among the two path vertices furthest from it and one nonneighbour on each disjoint edge. Either way the five weigh at least 58. Thus c ≤ 7, and s ≥ 29−c ≥ 22.

For c ≥ 3 choose two nonadjacent twelves. The display gives at least eight B neighbours at one endpoint. They are independent and include at most one twelve since Q ≤ 56. For c ≤ 2 there are at least 29−2c ≥ 25 elevens. Any triangle-free graph on 25 vertices contains an independent seven, by taking seven neighbours or extending an independent six among at least eighteen nonneighbours.

Finally each twelve of internal degree at most twelve has at least s−13 ≥ 9 nonneighbours in B. Four independent vertices among them extend it to weight at least 56, so all four are elevens. The replay commands are `python3 Six.py` and `python3 Seven.py`.
