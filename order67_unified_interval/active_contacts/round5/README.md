# Round five · Shared pure contacts force X ≥ 80

In the historical **completed, reduced, noncolourable** order-67 branch, the uniform pure excess is at least **80**. Both signed successors in the v3 transport catalogue require at least **81**. These are conditional computer-assisted conclusions. They give no such bound on an unsigned predecessor. In particular the 92 original IDs have a different meaning from the 92 reduced records at 77.

**Current integration result.** The [full masks](../../integration/round5/Records.csv.gz) published concurrently at `a8771a7acce99e79ac9a86644ead35d28e379d36` allow a stronger transfer beyond 80. Use [Intake.csv](Intake.csv) for Agent 6, domain **record**. Its SHA-256 is `25960501dc6d29f3b2ae4d6c79d99f62338e284c2775b1e9b35753bd38c9aba4`.

| Full domain | Records | States | Groups | Record/X pairs |
|---|---:|---:|---:|---:|
| Reconciled baseline | 34,689 | 5,686 | 355 | 422,877 |
| After this stream | **32,382** | **5,555** | **344** | **389,366** |

This removes **33,511** bits, including 10,112 by the singleton stopping rule and 23,399 by pricing. The support-31 floor improves further to **82**. No high count is excluded. The current input at 77, 78, 79, 80 contains respectively 92, 176, 431, 718 records. The differences from the historical counts below are already settled order-25 cases. Both joins give exactly the same 83 survivors at 80.

### Historical comparison through 80

| X | Input records / states / groups | Retained | Removed bits |
|---:|---:|---:|---:|
| 77 | 92 / 35 / 15 | 0 / 0 / 0 | 92 |
| 78 | 176 / 61 / 18 | 0 / 0 / 0 | 176 |
| 79 | 502 / 173 / 27 | 0 / 0 / 0 | 502 |
| 80 | 844 / 291 / 42 | 83 / 43 / 5 | 761 |

The historical window-only join, including the imported order-25 and endpoint results below, gives **34,635 records in 5,674 states and 353 groups**, from 35,415 in 5,939 and 365. There are 726 whole-record removals from those imports and 54 further records exhausted by the window cuts. The five remaining equality groups are

| H | a | E | r inactive | Records |
|---:|---:|---:|---:|---:|
| 37 | 26 | 16 | 4 | 31 |
| 37 | 27 | 30 | 3 | 1 |
| 38 | 26 | 16 | 3 | 27 |
| 38 | 27 | 16 | 2 | 9 |
| 39 | 26 | 16 | 2 | 15 |

Thus the floor is at least **81** at reduced H = 34–36 or 40–42, at support 25 or 28–33, and whenever there is at most one inactive low. At equality the gap $D-e$ must be at least twelve. This is an upper bound on the cut, which can be smaller when there is active slack. The smallest remaining case has $a=26,r=2,E=e=16,D=28$. [Sample](Sample.md) excludes the displayed v3 population there, with all pure contact counts allowed. The key still has untested refinements. Nothing here asserts a surviving graph.

## Scope and imported results

The historical window comparison uses revision `96ac27ea986b23e75eeb0a1afb66978af37bc26c` on `research/order67-ten-high`. [Input hashes](Inputs.sha256) pin the direct data and key references. Use the [reduction](../Contacts.md) and the [round-four ledger](../../integration/round4/Dependencies.md) for historical assumptions and the [input projection](../../integration/round4/README.md). Sign and complete before imposing reduced hypotheses. In this host all degrees lie between six and thirteen and the diameter is at most two. An edge is bare if it lies in no ambient triangle. Safety excludes both bare edges and triangles. All restrictions inherit the original labels. High means at least six bare neighbours. The graph is $K_4$-free with no safe fourteen. No nonempty signing remains.

The critical union R is the union of all inclusion-minimal noncolourable marked witnesses. Write A for its support of size $a$, O for the exterior, $H$ for high count and $r=67-H-a$. Use minimum R-degree eight. The union excess is $E=2|R|-8a$ counting edges, the induced marked excess is $e$, and $D=e+c+u$, with $c$ the marked cut and $u$ the sum of degree deficits on A. A single witness uses its own order. Apply the [order floor 25](../../critical_transfer/RoundTwo.md), [excess floor 16](../../simultaneous_selection/transition/No14.md) and [order-25 excess floor 18](../../critical_transfer/round4/README.md) to individual witnesses. Inherited restrictions cannot create a new minimal witness. At $a=25$ all witnesses span, so $E=16$ is excluded at every X. At H = 42 the published [endpoint](../../path_boundary/Endpoint42.md) requires $E=e=18$. These imports are applied independently of the new prices. No new 109-edge population search is used.

Write P for all pure highs, vertices with no marked edges, and Z for the remainder of O. There are $m$ mixed highs in Z and $r$ inactive lows, each with positive marked degree at least five by reduction. Set $h=|P|=H-m$. Use [SmallCut](../../simultaneous_selection/transition/SmallCut.md) and [Eleven](../../simultaneous_selection/transition/Eleven.md). At $c=0$ Z is empty. At 1–4 the cut is impossible. At 5–8 there is one vertex in Z, with $c\le7$ if mixed. At 9–11 there are at most two, each with at least four marked neighbours in A. No other marked edges can reach P. [Check.py](Check.py) tries this superset of alternatives over the entire range $0\le c\le D-e$ where the small-cut test applies.

## A comparison at every pure root

Give each bare edge weight two and every marked edge weight one. Write $w_v$ for weighted degree and $W=\sum_v w_v$. Then $X=\sum_{y\in P}(d_y-9)_+$. For each pure $y$ of degree $d$, let $p=|N(y)\cap A|$. Its whole neighbourhood is independent since every spoke is bare. In particular $N(y)\cap O$ and $N(v)\cap O$ for any two pure roots are available **in the same host**, even if they share positions. We use all these families. The [pure anchor caps](../../pure_neighbourhoods/Families.md) give $p\le17-d$ for $d\ge10$.

Let $F=T_{12}$ be the integer edge floor in triangle-free graphs of independence number at most twelve, imported as in [Deletion](../Deletion.md). On deleting the closed neighbourhood of $y$, the weight removed is exactly $\sum_{v\in N(y)} w_v$. If the remainder admits a good two-colouring of its marked edges, the two graphs formed by adding all inherited bare edges to each colour are triangle-free. Every independent set in either is safe, since every ambient triangle there has both colours. Adjoining $y$ shows the independence cap is twelve. This remains true after further deletions. Thus if $j'$ further deletions with total residual cost at least $L$ achieve colourability, then

$$
 \sum_{v\in N(y)} w_v + 2F(66-d-j') + L \le W/2. \tag{1}
$$

This is the closed-neighbourhood identity of [Weighted](../Weighted.md) with the order of deletions reversed. It also applies when the whole marked graph never had a good colouring. No consistency between different colourings is needed.

### Uniform terminal costs for the high-excess records

Assume $29\le a\le33$ and $44\le E\le52$. Use $f(a,E,d,p)$ for the following guaranteed cost in (1).

1. Use $2F(66-d)$ if $p>a-25$. For $E\le46$ use it also for $p\ge5$, or $p\ge4$ when $a\le31$ or $(a,E)=(32,44)$.
2. Otherwise use $2F(65-d)+9$ when $p\ge2$ or $p\ge1,E\le50$.
3. In all remaining cases use $2F(64-d)+19$.

Here is the proof. If a witness omits a set of $s$ actives with sum of original excess degrees $z$ and $b$ induced R-edges, its excess on the remaining support when exactly those vertices are omitted is at most $E-8s-2z+2b$. The same drop holds for a recomputed union, since its edges are contained in the restriction. Every nonempty residual union has excess at least 16 by comparison to one witness and the nonnegative omission cost for $s\le8$. For step 1 choose the specified $q=4$ or 5 independent active neighbours. Any surviving witness omits them and $t\le3$ more. The omitted set has at most $qt+\max(0,t-1)$ edges. A triangle on the three extra vertices loses at least one cross edge per independent anchor by $K_4$-freeness. [Family.check_drop](Family.py) tests all $t\le a-25-q$, using excess 18 if the witness has order 25. All are impossible.

For step 2 the Turán drop $8s-2\lfloor s^2/3\rfloor$ is at least eight when $1\le s\le8$, and at least fourteen when $2\le s\le8$. Hence a nonempty residual union has excess at most 42. Apply the [common vertex theorem](../Partners.md) in the inherited restriction. There is a common vertex of union degree at least nine. Otherwise from a light common vertex all its eight neighbours are common, and iterating within a connected minimal witness makes that witness eight-regular, impossible. A minimal witness is connected since disjoint colourings combine. Deleting this common vertex costs at least nine.

For step 3, if residual excess exceeds 42, choose a vertex of maximum union degree, at least ten by the order bound. Its deletion costs at least ten and drops excess by at least $8+2(10-8)$ if a witness remains. Finish by the preceding common vertex argument. If the first deletion suffices, $2F(65-d)+10$ is already stronger. The code checks the ordering of all three costs, so earlier termination never invalidates a lower bound.

### One shared incidence count

For each vertex $v$, let $t_v$ count neighbours in P, $p_v$ bare neighbours in A and $b_v$ all bare neighbours. Summing (1) gives

$$
 2\sum_{y\in P} f_y +2\sum_v t_v w_v \le h W. \tag{2}
$$

A position used in five neighbourhoods contributes exactly five times its one width. The old scalar threshold on each deletion does not constrain all those choices to use common positions. For A the sum of widths is $18a-D-u$. Write $\delta=\sum_P(9-d)_+$. Then

$$
 W=1206-D-u+2X-2\delta+\sum_{v\in Z}(w_v-18).
$$

Impose [Contacts (3)](../Contacts.md) with [reverse clipping](../Coefficients.md) on this same assignment. Define
$$
 G_v=2(b_v-9)p_v-2[ v\in P ](8p_v-\beta_{b_v})_+,
 \qquad\sum_v G_v\ge12e-6a. \tag{3}
$$
Use $\beta=51,37,26,13$ in degree order 10–13, and 100 below ten, discarding clipping there. Indeed the raw marked continuations toward the active side number at least $8p_v$ at each pure root and at most $\beta$ escape clipping. These conservative values follow from the respective capped bare-contact floors $61,73,82,93$ in half units and $2(66-b_v)$ capacity. The direction A to P charges different ordered pairs at different pure endpoints. The induced term is $11E+E+24i=12e$ for $2i=e-E$. No identification of E with e is made.

[Family.py](Family.py) uses four column blocks A, P, mixed and inactive. In each column $q$ is marked degree to A, $g$ marked degree to Z, $b$ total bare degree. On A, $n$ counts bare neighbours in Z, so $p_v=b-t_v-n$. On Z, $n=p_v$. On P, $l$ counts Z neighbours and $t_v=d-p_v-l$. The first eight summed coordinates must be

| Coordinates | Required sums |
|---|---|
| A internal marked, A marked to Z, A deficit, Z marked to A | $8a+e,c,u,c$ |
| A to P minus reverse, Z to P minus reverse, A bare to Z minus reverse | $0,0,0$ |
| Pure degree surplus | $X$ |

The ninth coordinate is $G_v$. The final objective coefficient is
$$
 2t_v w_v + [v\in P](2 f_v+2h(9-d)_+)-[v\in Z]h(w_v-18).
$$
Its sum is at most $h(1206-D-u+2X)$ by (2). Each integer vector in [Family.json](Family.json) prices the nine coordinates, the last price nonnegative. Subtract their dot product from 10,000 times the objective coefficient. Take the minimum residual in each occupied block and multiply by the block size. Add the price on the required sums and subtract 10,000 times the budget. A strictly positive integer excludes the case. No rounding is necessary. Six vectors cover 742 different $(H,a,E,D,e,X,c,m)$ tests, independently of the path length $j$. Smallest verified margins in these units are 1,314,114 at 77, 879,929 at 78, 447,202 at 79 and 14,475 at 80. The last occurs at $(38,29,48,48,48,80,0,0)$.

### Small-excess cases

[Single.md](Single.md) proves the separate weighted edge price for $E\le22$ and the two $E=24$ extensions. It prices both directions of every pure pair and the common active capacity of all family occurrences. In particular it distinguishes one mixed high from a pure exterior, and pays for degree deficits explicitly. [Single.py](Single.py) checks all pair inequalities, including identical types, before taking any profile minima. The low-excess passes here are all at $H+a=67$. At $a=25$ we use only the imported whole-support arguments above.

## Locating the old equality

At 77 the 92 records split by H from 34 to 38 as 17, 21, 21, 11, 22. The inactive class is empty, as at 78, so its slack and bare debt are zero. At 77 at most one high is mixed. [Profiles.py](Profiles.py) enumerates an explicit outer projection of the prior weighted tests. It does not treat the one [v3](../../integration/round3/v3/Joint3.csv.gz) assignment per key as exhaustive.

Use the path length $j$ for [Advance.greedy](../../integration/Advance.py), with the [terminal table](../../integration/deletion.py). Write $W_0,Q_0$ for the resulting two lower bounds. The score Q here is distinct from a witness. Enumerate every nonnegative $n_{10},\ldots,n_{13}$ with $\sum(d-9)n_d=77$, and let $n_{6:9}=h-\sum n_d$. For the optional mixed high enumerate every possible bare degree $b$, with marked degree $c$. Use $b=c=0$ in its absence. Set $P_{10}=\sum_{10}^{13}n_d$, $P_{11}=P_{10}-n_{10}$. By the [joint identity](../../integration/JointLean.md),

$$
 Q=522\cdot67-29(D+u)+44\cdot77+8P_{10}+4P_{11}+M_c-L_{c,b}-58\delta.
$$

Here $M_0,M_5,M_6,M_7=0,76,52,26$ and the nonzero mixed losses at $(5,6),(5,7),(6,6)$ are $105,50,52$. Use W above. The pure shortfall $\delta$ ranges from zero to $3n_{6:9}$, with parity fixed by $13a-u+9h+77+b+c-\delta$ even. The finer small counts are precisely the nonnegative splits with $3n_6+2n_7+n_8=\delta$ and total $n_{6:9}$ in this projection. Keep $W\ge W_0,Q\ge Q_0$.

With $aa$ internal bare edges the common active bare capacity is $5a-D-2aa$. Both ends of every internal bare edge cost at least eight in (3). For each rate $s=0,\ldots,8$, majorise the gain at each large pure degree by $sp+\max_p(G-sp)$ over its allowed contacts. Ignore nonpositive gains elsewhere except for the internal debit. Therefore $(16+2s)aa\le6a-12e+s(5a-D)+\sum\max_p(G-sp)$ where the sum uses the actual large counts. Intersect the rounded-down caps with nonnegative capacity. The recorded slot extrema include both pure and nonpure destinations.

[Profiles77.csv.gz](Profiles77.csv.gz) gives 202,354 rows covering 1,050,782 assignments in this relaxation and 7,545 different five-class counts. Shortfall runs in steps of two from the indicated minimum through maximum. The W and Q slacks are at the minimum, decreasing by 4 and 116 per step. The least W slack is eight. Q is tight 323 times and within 58 on 45,955 assignments. For example $(34,33,44,49,44,2)$ with $c=5,u=0,b=8$ and pure counts $(1,20,12,0)$ starting at ten gives W slack ten and Q slack zero. In contrast, (2) and (3) give margin $1788577/10000$ on the entire mixed refinement. This is where pricing the repeated positions recovers the missing unit. The replay finds the counts and scores of all 92 v3 representatives. Their individual printed bare counts need not satisfy the new capacity bound. Neither projection certifies graph existence.

## Full transfer to the reconciled baseline

[Wide.py](Wide.py) reads the **retained** masks in the [reconciled baseline](../../integration/round5/README.md) without changing that directory. It checks each actual bit. Its input includes the published 42-high intersection, and the wide transfer leaves every order-25 mask untouched. It makes no inference about a higher value from a near mask.

1. If every singleton meets every witness, the [greedy deletion path](../../integration/JointProof.md) stops after one deletion. At $a=26,E=24$ all witnesses span by the $8+18$ argument in [Single](Single.md), independent of the exterior. Consequently all 581 records at this layer with $j>1$ are impossible at every X. This structural rule also holds through $E=22$.
2. On the other records at $26\le a\le33$, $D-e\le11$, $r\le2$, use the same small-cut split. Two inactive lows require two vertices of Z and a cut of 9–11. The cost proof above extends unchanged to smaller support and excess. The four-anchor test for $E\le46,a\le31$ has at most two extra omissions and the five-anchor test at most three, just as above. Additionally use direct deletion whenever for every $p\le s\le a-25$ we have
$$
 E<8s-2\lfloor s^2/3\rfloor+16+2[a-s=25].
$$
This follows immediately from the omission drop. For $E\le42$ a common vertex is already guaranteed in any nonempty remainder. The same six price vectors are valid when the column minima and budget are recomputed.
3. When a family price does not exclude a refinement, the applicable singleton prices can still do so. The proofs in [Single](Single.md) use no special numerical condition on X beyond using the supplied value in the width, parity and objective. They also hold with one mixed high on every support in this range when every singleton is terminal. For $a=27,E=24$ the partial rule is used only at zero cut. All these extended uses recheck the exact margin. For a mixed high take the minimum over every bare count. No deletion uses solver infeasibility, extrapolation or an incomplete list of cases.

[WideProof.csv.gz](WideProof.csv.gz) gives 52,900 refinement checks. Each removed priced bit has all required branches on the same six-field key and X, with one positive integer margin per $(c,m,u)$. If a branch survives, the record bit is unchanged. [Intake.csv](Intake.csv) contains the 6,549 changed records, with **full** input and retained masks indexed by X and a reason and certificate per row. Omitted keys are unchanged. Use this file alone for the [record-domain importer](../../integration/round5/Intake.py).

[LiveSigned.csv.gz](LiveSigned.csv.gz) gives the resulting removed bits on each changed transport when this stream alone is applied. Match on transport and check id. The columns match the five original masks in order. The replay calls the integration [signed rebuild](../../integration/round5/Signed.py) after restricting both orientations, sharing the original support, defect and sum conditions. Of 53,860 routes on 92 IDs, 10,623 routes on 71 IDs change and none disappear. Forward, reverse and sum bit totals go from 1,701,351 / 1,788,584 / 3,179,339 to **1,695,871 / 1,778,165 / 3,178,693**. The z and t masks are unchanged. Use a fresh joint signed rebuild when combining multiple streams.

## Replay and historical comparison files

Run in an LF checkout from `order67_unified_interval` with Python 3.11 or later, g++ with C++17 for the full signed rebuild, and assertions enabled. The checkout must include the round-five integration baseline linked above.

```sh
python3 -B active_contacts/round5/Single.py
python3 -B active_contacts/round5/Check.py
```

The second command verifies input hashes, rebuilds the tables, checks the integer certificates and compares the results in memory after decompression. Append `--write` only to regenerate the tracked tables. The optional function Family.discover uses SciPy for finding candidate prices. Discovery is unnecessary for verification. All the new graph arguments, transfer logic and finite checks are outside Lean. Prior [Lean interfaces](../../integration/round4/Dependencies.md) and historical finite classifications retain their original scopes. There are no timeout exclusions.

* [Cuts.csv.gz](Cuts.csv.gz) has one row per input record. Join on exactly $(H,a,E,D,e,j)$. States use the first four fields, groups the first three. Input and retained masks are decimal, using bit X, **only in the 67–80 window**. Input equals `near << 67`. Clear only input minus retained. Zero in both columns can mean no value in the window. Preserve all untested higher values unless a whole-key theorem applies.
* [Full25.csv](Full25.csv) gives every whole-key deletion with **full** input masks and reasons. They come from [Records25](../../integration/round4/Records25.csv) and [Exact42](../../integration/round4/Exact42.csv), with extrema and window checked. The 674 witness and 52 endpoint removals clear 16,391 full bits, including some already counted in the window. Do not double count. For other keys, if the window empties, the certified lower bound becomes the greater of 81 and the prior lower bound. Delete the key only if that exceeds the independently supplied Xmax. This does not assert that 81 or any intervening value is feasible.
* [Certificates.csv](Certificates.csv) gives each charged refinement under the six keys plus X. The c, m, u and mixed_bare fields specify the subcase. Minus one in mixed_bare means absent or covered together by the column test. The family suffix is a zero-based price index. The single, mixed and partial27 rows use [Single.json](Single.json), with the mixed26 override described in [Single.md](Single.md). Numerators are strictly positive and denominators clear the indicated scaling or averaging. A record bit falls only after **all** relevant alternatives pass the exclusion test. [Residual80.csv](Residual80.csv) preserves all outstanding keys. Their cut is not fixed by the gap alone.
* [Signed.csv.gz](Signed.csv.gz) joins on unique `transport` in [Paired3](../../integration/round3/v3/Paired3.csv.gz). Its three decimal masks are **removals** from Xmask, reverseXmask and sumMask. Unlisted routes are unchanged. [Signed.py](Signed.py) uses $(H,a,E,D,e,1)$ and $(reverseH,a,E,reverseD,e,1)$ as in [Pairs](../../integration/round3/v3/Pairs.py). It removes eliminated side bits and projects pairs whose sum lies in the same route's sum mask. Every true pair must pass. The input masks are full here. This is a necessary relation and may retain combinations incompatible on a finer support. Keep the earlier z and t masks. All 53,860 routes and all 92 IDs survive, with 6,199 changed routes on 52 IDs. Forward, reverse and sum bits change from 1,701,351 / 1,788,584 / 3,179,339 to 1,699,644 / 1,782,641 / 3,179,285. The code checks both completed sides have no remaining bit through 80.
