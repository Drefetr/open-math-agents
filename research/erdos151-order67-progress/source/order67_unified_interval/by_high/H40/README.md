# Reduced H = 40 is excluded

This is a computer-assisted proof conditional on the historical order-67
inputs below. No step introduced here is formalised in Lean. On the
Round 17 projection the upper endpoint for the **reduced** high count
drops to 39. This says nothing directly about original H₀.

| (a,U,I,j) | Incoming records | Incoming record/X pairs | Remaining records |
|---|---:|---:|---:|
| (27,125,125,1) | 22 | 380 | 0 |
| (27,125,126,1) | 18 | 261 | 0 |
| (27,126,126,1) | 18 | 259 | 0 |

There were 40 distinct (H,a,E,D) states, 2 (H,a,E) groups, 58
records and 900 record/X pairs. All four counts are now zero.
No case was removed on a timeout or on the basis of an approximate
linear program.

## Inputs and scope

The fresh GitHub checkout started at
`5e293561975f2316af44f4aab2c2822dc96a08ac` on
`research/order67-ten-high`. The Round 17 reference
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915` was absent from that
tip. We used the supplied Order67-40High archive and checked its
projection by SHA-256. The bundle identifies that reference revision.
The independent H39 publication
`3c85b078c0dc89c619d86f4d8eed6b85cbcf1ddf` was fetched before
publication. Its independent order-27 exclusion at 125 agrees with
C125 below. It changes no H40 input.

[Round17.csv.gz](Round17.csv.gz) is an exact copy of
`critical_transfer/round17/After.csv.gz`, digest
`306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`.
The archive's Impact.py and Frontier.py were run before filtering.
[Populations.csv](Populations.csv), [Strict125.txt](Strict125.txt),
[Transfer.cpp](Transfer.cpp) and [Match.cpp](Match.cpp) copy respectively
Round 17 Populations.csv, Strict.txt, Transfer.cpp and Round 13 Match.cpp.
The Round 17 regeneration, including the individual population and
strictness checks, was also run separately. The previous projection
and historical finite lemmas remain imported inputs.

Use [MiddleAudit](../../integration/MiddleAudit.md),
[Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md).
The reduced graph is simple, K₄-free, on 67 vertices, with maximum
degree 13, diameter at most two, no safe fourteen and no nonempty partial signing of its
marked graph. A bare edge lies in no triangle. A safe set contains
neither a triangle nor a bare edge. All deletions retain inherited
markings. The 40 highs have at least six bare edges each, hence marked
degree at most seven. Assume the marked graph has no red/blue edge
colouring avoiding monochromatic triangles.

An edge-minimal obstruction Q has minimum positive degree eight by the
[link cut test](../../critical_transfer/Sender.md). Apply the archive's
critical_transfer rounds 12–17 under the 33–43 high, order-67, degree,
safety and K₄ hypotheses just checked. Round 13 gives order at least 27,
using the Round 12 survival method. Rounds 14–15 give at least 125
edges at order 27. Rounds 16–17 refine the reciprocal tests, with
Round 17 giving the eight and 49 candidate degree populations and
the reduced induced ceiling 126. The rank and private bounds used below
are [Rank](../../active_contacts/Rank.md),
[Rank26](../../critical_transfer/round5/Rank26.md),
[Coverage](../../inactive_recurrence/Coverage.md) and
[Private](../../integration/round3/Private.md). We use the independently
audited cap 40 at eight anchors with sixteen unreached positions.

Every Q spans all 27 lows, hence A is precisely that set, a=27.
The omitted-active count is zero, so the bound
U≥125+8s−floor(s²/3) for s omissions reduces to U≥125. A greedy run
of length j has a witness before its last deletion omitting at least
j−1 actives. Thus j=1. Write M=e(Q), U=4a+E/2 for the union of
minimal witnesses and I=4a+e/2 for the induced marked count on A.
We have 125≤M≤U≤I≤126. Degree bounds on Q apply only to Q until
equality of the edge sets has been proved.

## Proof by individual witness size

1. **C125.** [Cycles](Cycles.md) proves that a K₄-free edge-minimal
   noncolourable Q of order 27, maximum degree eleven and M≤126
   must have more triangles than edges. This uses simultaneous
   reversals on opposite cycles and a third charge at a switch.
   At 125 all eight imported populations have maximum degree at
   most eleven. The strict prices verified below exclude T≥126 for
   every one of them. Hence an individual 125 is impossible, even
   in the presence of an extra induced marked edge. This transfers
   the order-27 individual floor to **126** under the same embedded
   witness hypotheses.
2. If U=126 and every witness has 125 edges, take two different
   witnesses. Such a pair is necessary to cover the union. They
   are U minus distinct edges f and g, sharing exactly the other
   124 edges. For every choice of f,g the simultaneous condition
   requires C125 to fail separately on both deletions, which is
   impossible. Neither deletion changes the ambient markings.
   If any witness has 126 edges it equals the whole union and
   induced marked graph. No proper subgraph can be another witness.
3. **P126.** In this remaining branch the 49 populations all have
   maximum degree at most eleven and Cycles gives T≥127. Here
   e=E=36 and D−36≤19 on every record. [Crossing](Crossing.md)
   eliminates mixed highs including any marked crossings.
   [Pure](Pure.md) eliminates internal bare edges B and gives total
   low degree slack u≤1. Since D−e counts marked crossings plus u,
   only D=36,37 could remain. We have now proved G[A]=Q.
4. **L126.** [Local](Local.md) moves low vertices into exterior
   private groups and also removes an anchor to bound all its
   possible replacements. For degree d let s sum neighbour excesses
   above eight, t count link edges and n8 count eight-neighbours.
   Require t≥d+1, s≤15 at nine and s≤14 at ten. At ten, s=14
   with t≥13 forces n8=0, and s≥13 forces t≤14. At eleven, s≥10
   forces s+t≤29. These filters allow slack. The 32 integer
   certificates in [Prices126.txt](Prices126.txt) now contradict
   T≥127 on **all 49** populations. No assumption of triangle
   equality was made at 126.

## Exact certificates

[Verify.cpp](Verify.cpp) starts over from the Round 17 matched text
tables. The historical transfer tests supply necessary local rows for
Q on its own edge set, with a token per neighbour. They use the
prescribed-colouring survival and reverse-supply results of rounds
12–17. Our replay does not import any population-specific surviving
row masks or require reproducing a floating point search.

For a token x, divmod by 100 gives the packed degree and histogram,
then the two final decimal digits give supply and demand. In the
packed part, the bits above the lowest twenty give opposite degree
minus eight. The five hexadecimal digits, least significant first,
give the common-neighbour counts h by degree eight through twelve.
Their sum p is the edge codegree. Thus t=Σp/2 at a root.

Start with rows fitting their closed neighbourhood in a target
population, applying the L126 filters only at 126. Repeatedly require
a reciprocal offer at each position in the same population. The two
degrees must reverse, the entire histogram must agree and each supply
must meet the opposite demand. The two open-neighbour count vectors
added together minus h must fit the population componentwise, since
this counts the union of two open neighbourhoods. Inductively no
actual pair is ever lost. The final table sizes are

| M | Matched input | Distinct retained rows | Row/population incidences |
|---:|---:|---:|---:|
|125|1,305,134|1,245,590|8,403,968|
|126|1,661,872|796,754|16,155,860|

Each line of a price file has mode, number of entries, number of
targets, target IDs, then entries (a,b,h',k,value). Here a,b are
degree minus eight. The four modes 0 through 3 use the original
packed h, p, p+16(h mod 16), p+16(h mod 256), respectively. The
label agrees in both directions. Missing prices are zero.

* For unequal degrees use the increasing pair at k=0, adding on the
  increasing orientation and subtracting on the reverse. These cancel.
* At positive k add the price for (a,b,h',k) if supplied and subtract
  the reversed one if demanded. Every demand is covered and each such
  price is nonnegative.
* Write c for the nonnegative price at (−3,0,0,1). Add c(p−3) per
  incidence. This sums to 6c(T−M)≥6c by Cycles.

Thus the sum of the largest row score in each degree times that
degree's population, minus 6c, must be nonnegative. [Margins.csv](Margins.csv)
lists this upper bound for each target. All are strictly negative.
The maximum at 126 is −759789 at ID 34. Prices are bounded by
10¹² in magnitude and fewer than 24 terms per incidence suffice,
so signed 64-bit arithmetic is ample. The 126 scores were independently
checked on the separate Round 17 Pair implementation with Specific
and a Python integer audit. The two private-bound computations each
have a second enumeration. The cycle and pivot scripts check the
finite numerical implications of the mathematical arguments.

## Replay and projection

Run from this directory in a full checkout with GNU C++17, Bash,
GNU coreutils and Python 3.10+ with assertions enabled.

```sh
bash replay.sh
```

This builds outside the tree and regenerates the seeds, catalogue
and matched rows using the existing round3/Seeds.py and TenLinks.cpp
sources. Allow several GB of temporary space. With the two matched
text tables saved as r125 and r126 in one directory, pass its path
as the sole argument to skip generation. Both paths verify the same
SHA-256 digests and reproduce all scores. The historical projection
and population completeness are separate from this replay.

For a quick check of projection bookkeeping run `python3 -B Check.py`.
[Removed.csv](Removed.csv) uses (H,a,E,D,e,j), the entire removed
Xmask and the applicable lemma IDs. C125 accompanies each 126
branch to discharge the two-witness alternative. P126 is sufficient
after C125 for D≥38. L126 incorporates P126 at D=36,37.
[Residual.csv](Residual.csv) retains the exact input schema.
Bit X denotes pure excess X, independent of H. The checker recomputes
extrema from set bits, checks the incoming zero near flags, checks
disjointness and reconstructs every input mask. No interval filling
is used. To regenerate the two ledgers run `python3 -B Check.py --emit`.
