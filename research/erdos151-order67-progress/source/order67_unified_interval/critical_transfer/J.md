# The ten-position exception cannot occur

This gives a separate check of the small-complement step in
[the order-25 proof](RoundTwo.md). It also supports the local
[106-edge exclusion](No106.md) and the [eleven-position bound](Eleven.md).
Run `bash replayLocal25.sh` for all three checks. In these three notes R
denotes a residual vertex set, distinct from the critical union.

Use the hypotheses and verified catalogue of [TenPrecolour.md](TenPrecolour.md).
All degrees and neighbourhoods here are in the 24-vertex witness Q. Write X for
any triangle-free set and W for a disjoint set. An all-blue prescription on X
specifies only the edges internal to X. Suppose it cannot be extended to a good
colouring of the induced graph on their union.

**At least eleven positions are needed in W.** For a minimal failure with at
most ten positions, the head calculation and the argument in TenPrecolour force
exactly ten and the graph J, with each of the six original vertices in its
subdivided bipartite graph having degree ten in the union and therefore in Q.
Choose one of these six vertices u away from the subdivided edge. It sees
the three originals of the opposite class. All three are tens. In the link
at u they have at least three common neighbours, namely the independent triple
joined to the subdivided bipartite graph in J.

No such configuration occurs in the earlier labelled ten links. Run
`python3 -B checkJ.py "$d/all"` on the unmodified output of `patterns.cpp`
in [replayTen.sh](replayTen.sh). Among 93,939 ten links there are 36,033
choices of three ten positions. Every triple has at most two common neighbours
in the link. This check uses the old rules allowing J, so the exclusion does
not assume itself. The same proof rules out failure on smaller W by choosing a
minimal failure first.

At equality every member of W must see an edge in X. Otherwise move it into
the blue prescription, preserving triangle-freeness and leaving only ten
outside. In particular the crossing count must be at least 22 and X cannot
have at most four vertices or at most three edges, by the five-colour argument
in TenPrecolour.

More generally at least nine members of W must see an edge in X when
|W| = 12. Two nonadjacent exceptions could be moved together, so the
exceptions form a clique. At |W| = 13 at least five must see an edge in X.
Indeed an independent triple of exceptions can be moved together. If nine
exceptions existed, each of these nine would have at most three nonneighbours
among them because the nonneighbours form a clique. Each also has at most
five neighbours, since a triangle-free graph on six vertices has an
independent triple. This would give nine degrees equal to five, impossible.

There is a separate simultaneous restriction if W is minimal for failure.
For each y in W, its neighbours within W can induce neither an independent
set nor a spanning star. In the independent case, first extend on deleting y,
then use blue spokes to W and red spokes to X. For the spanning star, instead
give its centre a red spoke and use blue spokes to its other leaves. Among
neighbours of y in X, use blue exactly for those seeing the centre. These
blue neighbours are independent and miss all the blue leaves by K₄-freeness.
Edges inside X are blue, so red spokes into X do not conflict. This again
restores y. In particular the minimum degree in W is at least three.

If all W are chosen inside a common residual R over several successful
prescriptions, a vertex removable in R is absent from all such minimal W.
The property of having an independent or spanning-star neighbourhood is
preserved by induced deletion. Repeatedly deleting removable vertices of R
therefore leaves a graph containing all the minimal W simultaneously, of
order at least eleven.

## A residual bound independent of J

For a ten v, write S for its neighbours and R for the remaining thirteen.
The historical checkpoints in `order67_exclude43`, transferred as in
[Order24.md](Order24.md), give the following necessary condition.

    e(R) ≤ 35  implies  minimum degree in R ≥ 3.

Here the specific pivot has degree ten. Checkpoint 08 requires at least 34
edges if R has a vertex whose internal neighbourhood is independent or a
spanning star. Checkpoint 09 excludes 34 under this condition and all but two
representatives at 35. The two integer checks in the first section of 10
exclude those representatives with gaps 17 and 3. Internal degree at most two
always gives one of the two indicated neighbourhoods. This does not use the
weaker bound for a general triangle-free ten-set with a pivot of outside
degree at most one.

In the enlarged prescription of TenPrecolour put U = R minus W, r = |U|.
For n = 10 the preceding results allow only r ≤ 2. If e(R) ≤ 35 use
d = max(3,4−D) in both the crossing and the omitted-edge bounds. In addition,
when Z is the set of deleted positions in S, their contacts into R satisfy

    e(Z,R) ≤ weight(R) − weight(U) + e(Z,U) − e(U,W).

Indeed each member of W has degree at least eight in W together with the
remaining positions of S. This gives a bound on its lost neighbours, and
summing gives the inequality. For a ten, checkpoint 11 bounds the sum of
the positive parts of |N(x) ∩ S|−4 by D over x in R. Consequently
e(Z,U) ≤ min(r |Z|, 4r+D). Also

    e(U,W) ≥ 4r + weight(U) − D − 2 floor(r²/3)

by counting degrees in U and using the same contact bound and K₄-freeness.
Use these alongside any other valid lower bounds. If the counts of eights and nines in R
are a and b, then weight(U) ≥ max(0,r−a) + max(0,r−a−b).

## Replay

From this directory with C++17, Python 3.11 or later and assertions enabled,
generate the old rows. The alternative checker fixes the opposite triple
first and counts its common tens, independently of the Python triple loop.

```bash
set -eu
d=$(mktemp -d)
g++ -O3 -std=c++17 patterns.cpp -o "$d/patterns"
"$d/patterns" "$d/all" "$d/bins"
cmp "$d/bins" tenPrecolour.txt
python3 -B checkJ.py "$d/all"
g++ -O3 -std=c++17 auditJ.cpp -o "$d/auditJ"
"$d/auditJ" "$d/all"
```

For the residual bound, from the historical `order67_exclude43` directory,
run the following. These depend on the original generated tables, previous
proofs and graph censuses. The short replay checks the certificates used
for the removal bound and leaves the full census as an inherited input.

```bash
set -eu
d=$(mktemp -d)
bash replay08.sh --short
bash replay09.sh
bash partial35_09.sh "$d"
for x in patterns10 extend10
do
    g++ -O3 -std=c++17 "$x.cpp" -o "$d/$x"
    "$d/$x" <two35_09.txt >"$d/$x.out"
done
python3 -B check10.py "$d/extend10.out" "$d/patterns10.out"
```
