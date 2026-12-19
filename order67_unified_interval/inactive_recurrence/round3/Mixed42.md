# Comparing at every exterior root

Work throughout under the reduced H=42 assumptions of [closure43](../closure43/README.md). Put c=D−e−u for the marked cut, n=m5+m6+m7 for the mixed population and K=125−e−2B−u for the whole cut. A vertex has bare degree b, marked degree h and weight w=2b+h. Write W for total weight. At a high y let k be its number of active neighbours, j the marked ones and q=b+h−k. Only mixed neighbours can receive marked edges in the exterior, so j≥h−(n−1) when h>0. Use the imported [anchor limits](../../pure_neighbourhoods/Families.md) for pure b≥10. All sums in this note refer to the original labels.

## A comparison after deleting one active

Every critical witness spans the 25 actives. After deleting **any** active v the remaining marked graph admits a good colouring. Each colour with the bare edges is triangle-free with independence at most thirteen. The two edge counts add to W/2−w(v). Choose v separately at each y. Prefer a marked active neighbour if there is one, then a bare active neighbour. If k=0 maximise w(v) less the weight of its edges to the neighbours of y.

In each comparison remove y and its remaining neighbours. With comparison degree d at y this leaves 65−d vertices with independence at most twelve, since an independent set extends by y. Use the edge floor T(i) at order 66−i from [deletion_rows](../../active_contacts/deletion_rows.py), namely F12[25−i]. Let

    a = b + [k=0 or j>0],    m = h − [j>0],
    T* = min over 0≤i≤m of T(a+i) + T(a+m−i).

Indeed the two comparison degrees use all remaining bare spokes and split the remaining m marked ones. Deleting a bare neighbour lowers both degrees by one and hence cancels the shift from 66 to 65.

The number of removed edges is precisely the sum of the remaining neighbours' degrees in the respective comparison, by triangle-freeness. In the original graph charge w(z) at each bare neighbour z and b(z) at each marked one. With v a neighbour, an edge from v to a retained neighbour can occur only if it and both spokes are marked. It cannot damage the bare-degree lower bound. The term w(v) pays its original charge, with at least eight left over at a marked spoke since v is active. At k=0 the lost charges are bounded by the edge weight from v into the neighbourhood. The maximum net payment is at least the ceiling of (450−D−u−2K)/25, hence at least seven on this entire input. This follows by summing over all actives, since all neighbours of y then lie outside A.

Summing over the 42 choices of y, the right side 42W/2 charges 21w at each vertex. At an exterior middle vertex the resulting term is

    Δ = w(b−k+j) + b(h−j) − 21w + T* + 8[j>0] + 7[k=0].

At an active middle let d be internal degree, r internal bare degree, s total degree slack and j marked cut degree. Then b=13−d−s+r−j, w=13−s+b. Its term has the integer lower bound

    w(13−d−s−j−21) + bj ≥ −288 − (d−8−r) − 18r + 16s + 3j.

[Mixed42.py](Mixed42.py) tests 8≤d≤12, 0≤r≤d−8, s+j≤13−d. Thus

    Σ_Y Δ ≤ 7200 + e + 36B − 16u − 3c.

## A second constraint on the same columns

The q exterior neighbours form a safe set. Let S be the sum of their contact counts. Write l for the largest of zero, 25−13k by diameter, and the safe-set floor. For B≤3 use [Recurrence](Recurrence.md). When q>8 each additional vertex after the cheapest eight costs at least three. For B≥4 use the [Caps](../../pure_neighbourhoods/five/Caps.md) and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) missed-set bounds. For t=5,…,13 use (7,12,14,16,18,21,22,24,25)−B, including the one-edge improvements at six and seven. If the cheapest t cost at least z the rest cost at least ceil(z/t) each.

At pure b≥10 let p=max(l,2(25−k)−β) using the exact [active contact budget](../../active_contacts/Coefficients.md) implemented by contacts.budget. Else put p=l. The pure-root bound counts bare paths of length two into the active set. The exterior middles supply at most S, and the active middles contribute at most the sum J of their internal bare degrees. Thus p≤S+J, taking J=0 when no refinement is made. Each active with positive internal bare degree has at most four exterior incidences, so the total J is at most 8B. Since Σ S=Σ kq we obtain

    L = l−kq,   P = p−kq,   Σ L ≤ 0,   Σ P ≤ 8B.

For B=0 the minimum of 3Δ+37L+11P+552k for h=0,5,6,7 is respectively 1830,1914,1944,1974. This already gives 549e≤13740, excluding e≥26 even without the independent-prefix calculation. [Cut42.lean](Cut42.lean) checks this summation.

## Local exchange and finite prices

Let C be the local charge with t=665 from [Triple42](Triple42.md). For j=0 and k=2,3 use 0,70 respectively, with dirty credit charged globally. Otherwise minimise over the sorted internal degrees of the k contacts using [Prices](../closure43/Prices.md). Write mass for their sum and M for the sum of the first j entries. The union has size at most U=25−k+j[j≥2]. Put η=max(0,mass−U), T=max(0,mass−2U). The lower bound on loss is

    30(η+T) + 12 max(0,M−2η+T).

Indeed the true number of nonsingleton hits is twice the true union loss less the true multiplicity beyond two. This expression is nondecreasing in both losses. Add 55 less the sum of contact prices. For n=1 also take the stronger marked-single charge of Triple42 at j=5,6. The two bounds can be maximised here since all other exterior vertices have j=0. This gives Σ C ≤ 20185−665(e+2B)−455u+120B.

Finally use the 34 integer rows in WEIGHTS. Each multiplies the eight coordinates

    Δ, L, P, C, [k≤2], k, j, (b−9)₊.

The first five coefficients are nonnegative and multiply the bounds above and the cheap count from [Restore67](Restore67.md), Bare7 and EightThree. The last three multiply known totals K,c,X and are unrestricted. Linear optimisation helped select rows. Verification uses integer arithmetic only.

For each row first take the minimum per marked degree h over all high columns. From each column subtract its corresponding minimum. For B≤3 minimise the remaining cost separately by class 0,1,2,3,4+, retaining also a lower slope per unit beyond four. Explicitly if the last minimum is m, use the minimum of floor((remainder−m)/(k−4)) for k>4. For a population with g vertices in the last class and total excess t over the clipped cost, necessarily c≤3n+min(g,n)+t. Minimise the additional charge over the remaining [recurrence populations](Recurrence.cpp) at B,K. Different prices may use different minimisers. At B≥4 simply drop the nonnegative remainders. Compare with the available budget and intersect the implied lower and upper bounds with the actual X bits. There is no claim of optimal prices or simultaneous realisation.
