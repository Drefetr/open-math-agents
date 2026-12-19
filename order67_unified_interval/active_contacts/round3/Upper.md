# Pricing the completed 42-high exterior

Assume the [completed reduction](../Contacts.md), the inputs of [Weighted](Weighted.md), H=42 and a=25. The 42 exterior vertices are all high. Let B be the internal bare count, c=D−e−u the marked cut and n the number of mixed highs. By the [peeling and tightness bounds](../../inactive_recurrence/closure43/Prices.md), n>0 implies c≥3n+2. The others are pure. A high has at least six bare neighbours, and a mixed high has marked degree at least five, hence total degree at least eleven and bare degree at most eight. Only pure highs contribute to X.

## Root costs

For a high y let d be total degree, k the number of neighbours in A, q=d−k and T the q exterior neighbours. Put w(y)=Σ_{z in T} k(z). Count every exterior edge in both directions. Then

    Σ w(y) = Σ k(y) q(y).

This identity handles repeated appearances of the same active contact in several root costs.

1. T is safe. Use the weight floors in Weighted for B≤2. For larger B, the safe cap on missed active positions for an s-set is 13−s. Delete one endpoint of each bare pair and apply [Caps](../../pure_neighbourhoods/five/Caps.md) and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md). This gives the vector (7,11,13,16,18,21,22,24,25) minus B at s=5,…,13. At six use 11−max(0,B−1) by the one-edge extension. For any floor f at s≤q, sorting the weights gives w≥f+(q−s)ceil(f/s). For B=0 and q≥10 use w≥3q−5 by the equality obstruction in Weighted. Indeed equality at 3q−6 would force every weight at most three by the cheapest eight.
2. By diameter two, w≥25−k−k(13−q). At least 25−k−w actives outside N(y) miss all of T. Each of these must be reached by a path through one of the k active neighbours. For each such neighbour its neighbourhood among these missed positions joins T safely, so it covers at most 13−q.
3. For pure y, N(y) is independent in the ambient graph. Apply the imported low-contact caps 7,6,5,4 at degrees 10,…,13 from [Families](../../pure_neighbourhoods/Families.md). At degrees twelve and thirteen let J count internal bare edges incident with an active neighbour of y. No such edge can join two of the neighbours, so 0≤J≤B. On at most J active outsiders we can excuse a bare contact to an active anchor. Of the others, at degree thirteen every outsider has a bare contact to T since otherwise it could join N(y). At most one has just one bare contact at any specified anchor, since two would be nonadjacent and could replace it. At degree twelve there are at most three with no bare contact, since two nonadjacent ones could both join N(y) and a clique has size at most three. At most two singletons belong to any one anchor, since three could replace it. In each replacement the new positions are independent by the bare spokes, and the old neighbours are independent. Thus

       d = 13 implies w ≥ 2(25−k) − q − 2J,
       d = 12 implies w ≥ 2(25−k) − 6 − 2q − 2J.

   For all other roots put J=0. The total of J is at most 8B since each endpoint already uses at least eight internal marked and one internal bare degree, leaving at most four exterior contacts. Each edge is charged only via its two endpoints.
4. For pure y with d≥12, q≥7 and B=0, w≥3q−5. Equality at 3q−6 would give all private bare contacts by [RestoreSeven](RestoreSeven.md). Some label in T has at least three contacts, all outside N(y) because y is pure. Replace that label in N(y) by three of those actives. These three are independent and miss every remaining exterior label. Edges to the active part of N(y) cannot be bare. The resulting set is safe and has at least fourteen members.

Write W for the maximum of these applicable lower bounds and zero. This is `demand` in [Prices.py](Prices.py).

## One price for every support

For each rate (s,l,g,j) in RATES, maximise

    s x + g(kq−W) − l k − j J

over all allowed integer types separately for pure and mixed vertices, obtaining P and M. Use x=(d−9)₊ for pure and zero otherwise. The code allows the full ranges for k, subject to the imported pure caps. Since s>0, g,j≥0, the two preceding double counts give

    s X ≤ (42−n)P + nM + lK + 8jB.

Use the minimum rounded down over all rates. For example at B=0, K=107 and n=13, rate index 2 gives X≤92. Two supports at D=59 have cut floor 93. This test includes arbitrary surplus over the integrated floor.

## Refinement by clipped histogram

For B≤2 all clipped histograms through C=109−2B are covered by the recursion. This is enough since e≥16. Write L for the count in the last class and R=K−C. Reject negative R or positive R with L=0. All marked cut edges land on mixed highs, so c≤3n+L+R. This counts the excess over three only once per vertex. In particular at B=2, e=22, K≤99, every surviving histogram has L+R≤1, forcing c=n=0 and u≤1.

At B=0 reject any profile with 21 or more weights at most two. To see this, restrict F to any 21 such vertices. It has independence number at most six by the seven floor, so all degrees are at most six. Each vertex has at least fourteen nonneighbours, giving an independent five there. Therefore every vertex belongs to an independent six and all its contacts must be bare with weight two by [SixRestore](SixRestore.md).

Suppose two vertices share an active position. They are nonadjacent by bareness and cannot extend to an independent six. Their common nonneighbours number at most eight by R(3,4)≤9. Thus the union of their two neighbourhoods has size at least eleven. Each difference has size at most five, since it is independent and extends by the opposite vertex. Both degrees are consequently six with intersection of size one. Three sharers are impossible, since the third would have at least four independent neighbours in the common nonneighbours of the first two. Among 42 contacts there are at least seventeen positions used twice. At least seventeen vertices therefore have degree six. Each repeated position has a common neighbour witnessing the pair. That neighbour has degree at most five, since a neighbourhood of six must have distinct contacts. A witness of degree five sees ten contacts reaching at least seven positions by the cap-eight theorem, so accounts for at most three repetitions. A witness of degree at most four sees at most eight contacts and hence at most four repetitions. Four witnesses can account for at most sixteen, a contradiction.

For n≤1 all exterior edges are bare, so F equals the ambient exterior. Price histograms with L≤2 and R=0, and those with L=R=1. A sole mixed vertex would have all its at least five marked neighbours in A. Thus classes of weight below five are pure. For the possible weight-five vertex allow both statuses, using the weaker root tests and the upper contribution (d−9)₊.

For each root of class i<4, use all rows printed under its header by Weighted, extending each with every possible neighbour count in class four. For a root in class four explicitly enumerate all neighbour histograms respecting class sizes, testing the safe-prefix floors. The actual last weight is 4+R. Keep the degree range 6 through 13 and test w≥W with the generous J=B at degree twelve or thirteen. For each unordered class pair a<b the balance component is

    h_b [i=a] − h_a [i=b],

where h is this root's neighbour histogram. Each component sums to zero. [Prices.csv](Prices.csv) gives integer edge prices in lexicographic pair order. Subtract their dot product with the balance vector from one million times the upper contribution. Take the largest remainder for each occupied class, multiply by its size and sum. Divide by one million and round down. A missing class row or negative result certifies emptiness, recorded as −1. The verification re-evaluates every maximum with integers. The optional discovery routine alone uses SciPy.

Take the maximum such bound over the possible histograms, using 168 for an unpriced possibility. Then intersect with the scalar upper bound. At B=0 the only two clipped histograms at 104 have L=0. The first fails the 21-vertex test and the other has negative price or an empty class. Thus K≥105 here.

## An integral relaxation witness

At E=e=D=18, B=u=c=n=0, take K=107 and p=(0,0,19,23,0). [Example.csv](Example.csv) gives integer masses for the neighbourhood rows. They satisfy all class populations, edge balances, even within-class degree sums 114 and 154, and the root tests. Their X is 99, above the target 79. [Check.py](Check.py) verifies the masses directly. This is a witness for the specified upper relaxation only.

The missing condition is sharing of the same active positions across neighbourhoods. In this assignment all nineteen weight-two vertices have six neighbours among those nineteen. If two shared a position they would be nonadjacent and must have a common neighbour, else either neighbourhood could be extended to an independent seven. But their common neighbour would have six neighbours of weight two with a repeated position, contradicting the equality case of SixRestore. Thus all 38 contacts would be distinct in a set of size 25. The 21-vertex test alone does not see this smaller configuration.
