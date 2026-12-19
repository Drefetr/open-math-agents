# Transferring order-25 witness populations to a critical union

Use the hypotheses of [RoundTwo](../RoundTwo.md), the [25-set ceiling](../round3/README.md) and [No14](../../simultaneous_selection/transition/No14.md). The following test only needs a complete **outer** list of populations for each possible individual witness size. One may replace that list with a stronger verified one under the same host assumptions.

## Round-four consequence

At the reduced 42-high endpoint use [the Hall bound](../../hall/edge111/Order67Hall111.md) to replace 111 by 110 and 22 by 20 as upper limits for induced marked edges and excess. The [new witness list](Survivors.csv) and [union check](Union.csv) give zero, nine and 28 possible union populations at 108, 109 and 110 edges. Thus at induced excess 20 one of the following holds.

* E = 18. There is one spanning 109-edge witness. The induced marked graph has one extra edge. For the induced population increase two distinct endpoint degrees by one, respecting the ambient cap. The induced graph may have additional bare edges.
* E = 20 with a single 110-edge witness. All its edges are induced marked edges and conversely. Only now may one substitute its own marked degrees directly for the marked degrees of the ambient support.
* E = 20 with at least two different spanning 109-edge witnesses. Their single-edge omissions must be different. Their intersection has 108 edges. This intersection has a good colouring by minimality. A rigidity result forbidding two such witnesses with 108 shared edges in this host would force a 110-edge union to be minimal. A proof of at most 111 triangles in that union would suffice as well, by the strict count below.

There are 22 possible degree populations in the third case. Each also passes the population test for the second case. The six remaining populations at E = 20 require the second case. The historical data below explain how to rerun the test in a broader setting. Only the three cases above enter [Masks.csv](Masks.csv).

## When every witness spans

At 42 highs a noncolourable host has exactly 25 lows. Each minimal witness has order at least 25 and lies on lows, hence spans the same set A. This also holds whenever the support of the critical union has size 25 in the project interval. Let R be the union of the edge sets of all inclusion-minimal noncolourable witnesses Q. Write M for the edge count of Q, and M_R for that of R. Use the original labels on G[A].

    108 ≤ M ≤ M_R ≤ 100 + e/2 ≤ 111
    E_Q = 2M − 200 ≤ E = 2M_R − 200 ≤ e

Here e is the excess of the induced marked graph. At E=e=20 a 110-edge witness, **if present**, exhausts all the induced marked edges. It is then the unique minimal witness. Equality E=e alone says that each induced marked edge is in some minimal witness. If no individual witness has 110 edges there could still be a union of smaller spanning witnesses. For example, the tests below must consider 109-edge witnesses omitting different edges of R. At E=20 and e=22 there is also one induced marked edge outside R. At E=22 the single 110-edge witness test cannot exclude a union of 111 edges.

In the reduced 42-high host the older [v3 masks](../../integration/round3/v3/Hist42.csv.gz) at E=e=20 contain 32 distinct D values, 442 histograms and 11,085 histogram/X pairs. The following marginal ranges are from this historical input alone. B is the internal bare edge count and u sums the total degree deficits from thirteen.

| B | u | Histograms |
|---:|:---|---:|
| 0 | 0 | 1 |
| 1 | 0–1 | 2 |
| 2 | 0–3 | 52 |
| 3 | 0–4 | 281 |
| 4 | 0–2 | 104 |
| 5 | 0 | 2 |

At a vertex put g equal to its R-degree, i equal to its number of induced marked edges outside R, b equal to its internal bare degree and σ equal to its ambient degree deficit. Its internal degree is d=g+i+b, between eight and twelve by [Local](../round3/Local.md), and it has 13−d−σ exterior contacts. Therefore

    Σ i = e−E,    Σ b = 2B,    Σ σ = u,    K = 125−e−2B−u.

The sum of d−8 over the internal neighbours of any vertex is at most 14,13,12,10,4 at d=8,9,10,11,12 respectively. In fact the same bound holds on replacing each summand by d−8+σ. The clipped contact floor at the root is bounded by the raw number of exterior contacts of its internal neighbours. These inequalities use ambient degrees, so all extra edges count. The population test below uses just the degree range and spanning condition. No row is removed using an ambient minimiser's individual degrees.

## Which smaller witnesses could cover the union?

For each witness let F be the set of edges of R omitted by Q. All the sets F form an antichain under inclusion, and their intersection is empty. The first property follows from minimality of Q, the second from the definition of R. An empty F forces a single witness.

Fix a possible ordered degree histogram of R and label the 25 vertices accordingly. For each smaller size M allow every set of M_R−M distinct unordered pairs that lowers the degrees to an allowed witness population and leaves every degree at least eight. This test treats all pairs as available, so the omission sets can be tested before the common graph R is known. A proper union requires at least one candidate set and no pair common to them all. In this relaxed test those requirements also suffice for an antichain with empty intersection. Take all inclusion-minimal candidates. Removing strict supersets changes no intersection since every removed set contains a retained one.

At M_R=109 all proper witnesses omit a single edge. Two distinct allowed omissions are required. At M_R=110 there are three possible proper cases.

* For only 109-edge witnesses use the same singleton test.
* For only 108-edge witnesses use empty intersection among the allowed pairs of edges. Two disjoint pairs suffice. Without disjoint pairs an empty intersection requires the three pairs from a set of three edge labels. Indeed two intersecting pairs can be written {a,b}, {a,c}, and any pair meeting both and missing a is {b,c}.
* For both sizes a singleton and a pair must be disjoint by the antichain condition. These two sets already have empty intersection.

Thus a proof excluding every individual 108- and 109-edge witness on this support would force any 110-edge union to be a single witness. Excluding 110-edge witnesses alone only removes that single branch. On a support larger than 25 the calculation does not apply to the whole union.

## Triangle count of a proper union

There is also a strict triangle count independent of the histogram test. Take any inclusion-minimal family of witnesses covering R and let its size be r. Then R contains at least M_R+r triangles. Indeed, order these witnesses arbitrarily and count at the first one all its triangles, at least its size in edges plus one by [strict rank](Rank.md). In each later witness take the set of edges absent from all earlier ones. This set is nonempty by minimality of the cover and proper since any two witnesses share edges by 108+108>111. By the strict cut inequality of the same reference at least the size of this set plus one triangles of that witness touch it. None was counted earlier. The new edge sets partition R, giving the claimed inequality.

In particular a proper union pays at least two extra triangles. In the three overlapping pairs case at M_R=110, when no two omission pairs are disjoint and every witness has 108 edges, the bound is at least three extra triangles. This argument does not transfer the individual critical link tests to R.

## Exact verification and output

From this directory run the following for the preceding round's witness lists.

```sh
python3 -B Transfer.py ../round3/Survivors.csv prior-union.csv --through111
```

[Transfer.py](Transfer.py) takes an input CSV with columns M,E_Q,d8,d9,d10,d11,d12 and an output path. The default ceiling is 110 edges. The optional flag includes the 111-edge layer. Each missing input layer is treated as empty, so include all permitted witness populations through the requested ceiling, retaining any untested layers from the preceding list.

The output contains every arithmetic population of R, with M_R and E. The indicator single tests that population against the input at the same size. Each only column tests a **proper** union using only the specified smaller witness size. The mixed108_109 indicator applies only at M_R=110. The proper column allows any mixture of smaller witnesses. The keep column is the disjunction of single and proper. Where keep is one and proper is zero a realised R must be minimal. The outputs are necessary conditions only. The omitted edges, shared host graph, and individual critical links need not be simultaneously realisable.

The verifier uses the shapes of simple graphs with up to three edges after removing isolated vertices. With two edges these are a matching and a path. With three they are a matching, a two-edge path plus a disjoint edge, a three-edge path, a three-edge star and a triangle. Label each endpoint by its excess in R, at least its degree in the omission graph. Other vertices retain their labels. A shape with those labels fits if the population supplies the required counts and the resulting population is on the witness list. Permuting vertices within each degree class acts transitively on all possible edges between two specified classes, also within a single class. Hence an edge is compulsory over a shape's placements exactly when the shape uses **all** possible pairs in that class pair. Intersect these compulsory classes over the fitting shapes. Through 110 edges a second computation instead enumerates all labelled one- and two-edge deletions and checks every output flag.

For the round-three input, before the new exclusions, the counts are as follows. Proper branches can overlap.

| M_R | Arithmetic | Single | Only 108 | Only 109 | Only 110 | Mixed 108/109 | Any proper | Keep | Must be single |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|108|64|9|0|0|0| |0|9|9|
|109|84|44|22|0|0| |22|44|22|
|110|108|86|53|80|0|64|80|86|6|
|111|136|120|96|121|125| |125|125|0|

At 111 edges there are five additional populations in the union test beyond the individual list. At 110 none are added with these inputs, but 80 of the 86 pass a proper-union test. Recompute the union indicators after any change of the individual witness lists.
