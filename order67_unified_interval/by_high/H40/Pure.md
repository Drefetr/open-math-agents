# Removing the last internal bare edge

Continue [Crossing](Crossing.md) at M=U=I=126. All highs are pure,
B≤1 and inner degrees in G[A] are eight through twelve. Use its private
bounds and charging identity. Total degree slack u is allowed.

## Private additions and insertion

At a high y with two or three low contacts, these are independent.
For a contact x take S=N(x)∩A of size d with C reached highs and
clipped multiplicity w. Let c count the hits of a partner v in S.

* If v is not an internal bare endpoint, it is free at c≤1 and
  may join W. At c=2 or 3 put v into a private group at a hit
  whose removal leaves independent hits, possible since S is
  triangle-free. Otherwise ignore v.
* If v is such an endpoint, it is free at c=0. At c=1 or 2 use a
  private group, choosing the bare mate as pivot if present.
  Otherwise ignore v. At most one contact of y can be a bare
  endpoint, since two endpoints cannot share y.

Apply all moves at this root simultaneously, skipping private additions
at d=8 to keep group sizes at most five. Each added private member
misses all old members at its pivot by bareness. The graph on Y and
the moved partners is triangle-free by purity and partner independence.
An independent set on W and i groups still extends safely by the other
d−i anchors, since each moved partner has only independent marked hits
there. This gives group size at most 14−d, sufficient for d≥9.
With f free and b private additions we require

    C ≥ 40−Z(d)+f,   w ≥ max(C,2C−K(d,40−C+f)+b).

Separately insert a prefix of r free partners in descending inner
degree p as new anchors. This is safe. With a=Σ(13−p) over that prefix,
w'≤w+a and C'−C is nonnegative and at most

    min(a,13−d)                 for r=1,
    min(a−1, floor(a/2)+12−d)   for r=2.

For one insertion all new contacts are private. For two, y is shared
and previously unreached, at most 2(12−d) new contacts are private and
all others cost at least two incidences. This is the Round 17 insertion
count allowing slack. Take the minimum of C+w using these restrictions,
w≤5d and the ordinary floor on each enlarged anchor set. Sizes above
thirteen are impossible. Charge 60 times the excess of this minimum
over F(d) divided by 13−d. Impossible patterns permit arbitrary positive
charge. The payments are affordable as in Crossing.

## Integer check

Use prices (174,234,249,279,279) in degree order and gap

    378 − Σ price(p) + 60(η+T) + payments.

Use η≥h=max(0,Σp−27+k) throughout. Only k=2,3 use payments.
For each pair take g to be the least intersection of its class.
The ordinary classes are 0–1, 2–3, ≥4. For a pair involving the
bare endpoint (listed first when present) use 0,1,2,3,≥4.
For three contacts index pairs by the omitted index. With t triple
positions the remaining pair-only intersections give

    η+T ≥ t + max(h, 2t+Σ max(0,g−t)).

Use t=0 for two contacts and 0 through 4 for three since larger t
only increases this bound beyond its value at four. Minimisation in
[Pure.py](Pure.py) gives gap at least zero except at a high meeting
a bare endpoint where the lower bound is −9. There are at most 8B
exceptions. [CheckPure.py](CheckPure.py) checks actual overlap cells
and all subsets of free partners independently.

Summing as in Crossing gives the upper bound

    40·378 + Σ [(13−d)(120d−price(d))−60F(d)] − Σ σ(120d−price(d)).

The bracket values are 1050, −96, −1287, −2598, −4239. Before
increasing the inner degrees for bare edges and subtracting slack,
the maximum over the 49 populations is 1554. Each unit of slack costs
at least 786 and each internal bare edge costs at least 2·1146−8·9=2220
after exceptions. Thus 786u+2220B≤1554, proving **B=0 and u≤1**.
