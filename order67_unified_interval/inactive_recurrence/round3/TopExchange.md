# Exclusion of the pure layer at induced excess 28

**Result.** In the reduced noncolourable 42-high case, the 20 contact histograms at induced excess e = 28 are all impossible. Consequently E ≤ e ≤ 26. The exclusion uses the **induced** excess. It also removes this layer when E is smaller than 28.

## Imported inputs

Use the graph hypotheses and notation in [closure43](../closure43/README.md). Its [restoration and pricing argument](../closure43/Prices.md) gives B = u = m = 0 and 42 pure highs at e = 28. Every active vertex v has internal degree d from 8 to 12 and exactly b = 13−d neighbours among the highs Y. Every high y meets K(y) actives. Write kᵢ for the number with K = i. The imported list has K ≤ 4 throughout and N = k₃+k₄. At each active at most N−15 incident highs have K = 3, by the simultaneous triple count in Prices. This last bound uses restoration, not generic Hall.

Use the private-group bounds in [Coverage](../Coverage.md) including its cited tests at size ten. At size ten and z = 7, at most two groups have size four and one cannot select a four and seven other triples. Consequently if the total is 30 then every group has size three. Indeed with one four and at most six other groups of size at least three, the total is at most 28. With two fours, at most five others can have size at least three, giving at most 29. A four may always be trimmed to a triple.

## Count unchosen partners in the same comparison

Take S = N(v) ∩ A. For this safe set write c for the number of highs reached and w for the sum of hit counts clipped at two. For y adjacent to v with K = 2 or 3, take as partners those other active contacts of y sharing at most one internal neighbour with v. For all other y take no partners. The partners are independent, since y is pure. They are nonadjacent to v and each has at most one neighbour in S. Adjoining them all to S preserves safety since B = 0. Thus d plus their number is at most thirteen.

For **each** subset J of the partners, add those in J to S, forming S′ of size s. Let C be the unchosen partners. Write c′ and w′ for the corresponding two statistics of S′, still counting only Y. For this test use

    W = C ∪ {highs unreached from S′},     z = |C| + 42 − c′.

Use the original private groups of highs met just once from S′. The graph on Y ∪ C is triangle-free since C is independent and highs are pure. In W together with any i groups, every independent set has size at most 13−s+i. Indeed it extends safely by the s−i anchors outside these groups. Its high members avoid the retained anchors, its members from C have at most one neighbour there and any such edge is marked. Therefore all imported private bounds apply with this larger z. This step can be stronger than testing just the enlarged anchor sets, even when both tests allow exactly the same partners.

If the partners in J have exterior counts bⱼ, put I = Σ bⱼ, n = |J|. Since they all see y,

    c ≤ c′ ≤ min(42, c + I − max(0,n−1)),     w′ ≤ w + I.

The number P of private highs satisfies P = 2c′−w′ ≥ 2c′−w−I. Each group has at most r = 14−s members. Decrease r to three in the size-ten equality case above. Each new anchor contributes at most min(r,bⱼ−[n≥2]) private members, since y is shared when n ≥ 2. Also c′−c ≤ I−bⱼ+r for each j since positions outside the other new anchors' reach must be private to j.

The checker lists possible pairs (w,c) for each degree d and sorted list of partner degrees p by requiring a c′ passing these tests for every J. Write F(d,p) for that list. Empty lists exclude an incidence. When several highs meet v their lists must admit the **same** pair (w,c).

## Prices for triples and other incidences

Use L = min(5,max(3,N−15)), an upper bound on the number of triple incidences at each v, including when N−15 > 5. Take the indicated integer prices.

| L | U | V | A₀ | t | R₀ | R₁ | R₂ | R₃ | R₄ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 300 | 600 | −9720 | 9360 | 0 | 1200 | 1200 | −660 | −4200 |
| 4 | 1200 | 2340 | −35485 | 36185 | 0 | 4395 | 5630 | 0 | −8160 |
| 5 | 348 | 540 | −10017 | 9441 | 0 | 895 | 966 | −411 | −4008 |

At v put

    M = (U+V)db + A₀ + t(d−8) − Uw − Vc,     h = min(b,L).

For a nontriple incidence with list p take price a(d,p) equal to the maximum of M/b over F(d,p), increased if necessary to the explicit lower bounds in ROWS of [TopExchange.py](TopExchange.py). For a triple incidence with list p use instead

    max [M − (b−h)a(d,q)] / h

over q empty or a single partner degree, and (w,c) in F(d,p) ∩ F(d,q). In particular the empty partner list allows every pair from F(d,p).

The sum of prices at v is at least M. If there are no triples this follows immediately. Otherwise take the cheapest triple price T. Take the cheapest nontriple price a among the actual incidences, using the price for an empty list if all incidences are triples. Then ba ≥ M and hT+(b−h)a ≥ M. The actual triple count lies between 0 and h, so interpolation suffices.

## Summation

For each y write D′ for the sum of the degrees d of its active contacts. Let η be D′ minus the union size of their internal neighbourhoods and let T′ sum the multiplicities beyond two. The contribution to Σ(Uw+Vc) is (U+V)D′−loss, with loss = Vη+UT′. Since ΣD′ = Σ db, summing the bound at v gives

    25A₀ + 28t ≤ Σ_y (sum of incidence prices at y − loss) ≤ Σ_i kᵢ Rᵢ.

For the second inequality the checker takes every sorted list of K active degrees and every possible pattern of pairs with at least two common neighbours at K = 2 or 3. These pairs explain precisely the omitted partners. Put g equal to their number. Always η ≥ max(0,D′−25+K), since the K contacts themselves are absent from the union. At K = 2 also η ≥ 2g. For three neighbourhoods let j be their triple intersection, so T′ = j. If j = 0 then η ≥ 2g. If j = 1 then η ≥ 2+g. Otherwise η ≥ 4. This proves the loss bounds used to check every Rᵢ by exact rational arithmetic.

Every one of the 20 histograms violates the displayed inequality. For L equal to 3, 4 and 5 the minimum contradictions are 2160, 3975 and 1388 in their respective units. Run `python3 -B TopExchange.py` and compare stdout with [TopExchange.csv](TopExchange.csv). The checker verifies the arithmetic and the input histogram set. It uses no solver and does not reproduce the earlier graph enumerations.
