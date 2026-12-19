# An individual order-29 witness has at least 127 edges

Take Q as in [Floor28](Floor28.md), now of order 29 with M ≤ 126 and
Σw ≤ 20. Use the same inherited markings, inputs, notation and tests.
In particular the closed-star prescription X for a start v must fail,
and losing x and Z costs at most 126−65=61. Call v closed when x is
forced out and Z=L. We have e(R) ≤ M−6d−s/2. The new argument uses
several failures on R and also a stronger bound for a **single** failure.

## Degree thirteen

With 38 exterior vertices the same safe thirteen argument gives
5·13−s ≥ 2·38−13, so s ≤ 2. Neighbours have degree ≤10 so every
prescription has at most nine vertices here. A start forcing x out
forces Z=L since the light positions disappear and each of the at
most two heavies loses at least its weight in link neighbours. This
would give e(R) < 65.

Suppose no start forces x out. Every connected component of the light
positions has at most five vertices, since starting in it removes the
whole component. For each heavy, the components touching it contain
at most four light positions in total by starting at that heavy.
Thus any component of size five is isolated from both heavies. If it
exists, start in it. The remaining eight positions must induce a
strong link, hence a connected graph. Indeed two odd components would
require at least ten vertices and a single odd component of size at
most seven admits a cut with at most one uncut edge by the
[seven-position lemma](../../critical_transfer/Sender.md).
Connectedness and the four-position limit require both heavies
there. Among the six other positions, at most three are in components
touching only w for some choice of heavy w. Start instead at the other
heavy. After it and its touching components disappear, only the
isolated five can contain an odd cycle, since w has at most three
positions in its remaining component besides itself. This contradicts
the cut condition. If no light component has size five, starting at
any heavy leaves components of size at most five with at most one
five, again impossible. With no heavy the link would be bipartite.
This excludes thirteen and validates |X| ≤ 9 at all remaining centres.

## Several closed starts

For d=9 the seed bound t−s ≤ 11 gives e(R) ≤ 65. For d=10 we
have e(R) ≤ 66. At either degree eight or more closed starts are
impossible. As in [Floor28](Floor28.md), R has positive degrees.
A vertex of degree two through seven missing a closed start can be
removed for that start. If it sees them all it has degree at most
four by the cap twelve. At least two closed starts are adjacent
since otherwise at most two positions cover all link edges, violating
the cut condition. Thus the four-position path argument of Floor28
again permits removal for some start. At e(R) ≤ 65 this also excludes
degree one, leaving too high a degree sum. At e(R)=66, necessarily
d=10 and |R|=18, at least two vertices have degree one. They cannot
be adjacent. For their Q-degrees a ≤ b they share at least a+b−12
positions of L, exceeding a−4 if b>8. At a=b=8 the codegree cap
is three by the two-star test. Hence deleting both for one start
loses two edges, impossible.

At degree eight the seed inequalities s ≥ 4 and t−s ≤ 7 give
e(R)=65+B with B ≤ 4 whenever there is a closed start. Suppose all
eight are closed. Here |R|=20 and the deficit from degree eight in R
is 160−2e(R) ≥ 22. Degrees five through seven are impossible by
removal for a missed start. A degree-four position can be removed
for at least three starts. Indeed those preventing removal must all
see it and a fixed path endpoint by the four-position argument, so
are independent in L. An independent six would leave at most one
uncut edge. No two degree-four positions can be removed for the same
start, since the second removal still works by restricting a suitable
bipartition and the pair costs at least seven edges. Thus there are
at most two such positions.

Consequently at least two positions have degree ≤3. Remove two for
every start. Their degree sum is at most B+1, allowing adjacency.
At most that many incidences with L are missing at the pair. At least
four prescribed positions must remain for each failure on 18 vertices
by [the path lemma](../../critical_transfer/round3/Local.md). With
at most three positions, colour interchange handles a single edge,
and a two-edge path is covered by that lemma. Summing original
prescription sizes gives

    48−B−1 ≤ Σ |X| = 56+s−2t ≤ 50−s−2B,

impossible since s ≥ 4. This excludes eight closed starts at degree eight.

## A single closed eight-star at 65 edges

If d=8, e(R)=65 and v is closed, then |X|=9. Indeed every vertex
outside X has degree at least eight in R, since removal would leave
fewer than 65 edges and all degrees are positive. Likewise each
prescribed vertex has degree at least four, by the restoration at
three positions. The deficit 30 forces |X| ≥ 8.

If |X|=8, their degree sum is at most 130−8·12=34. At least six have
degree four and each such vertex must see exactly two X neighbours.
Its link must be a four-vertex path with both ends prescribed as above,
and that path has independence two. Hence b=e(R[X]) ≥ 6.

Call a position among the other twelve exceptional if it sees no edge
of X. Any two exceptions are adjacent and share an X neighbour.
Otherwise add both to X. The enlarged prescription is still
triangle-free, so the [ten-position extension](../../critical_transfer/round3/Local.md)
applies with ten prescribed positions and ten outside. This would
colour the original prescription. Thus if there are three exceptions
they form a triangle and their three shared neighbours are distinct by
K₄-freeness. Each of these exceptions needs at least two contacts.
There cannot be four exceptions. Counting two contacts per ordinary
position, one per exception if exactly two, and allowing zero for a
lone exception, gives at least 22 crossing edges. Hence 34 ≥ 2b+22
forces b=6. All six edges are inside the six degree-four positions.
Their twelve crossing contacts cannot supply two to each of even
nine ordinary positions. This proves the claim.

## Large centres and integer certificate

At d=11,12 the proof in Floor28 applies since e(R) < 65.
At d=10 it applies whenever s ≥ 3, again giving e(R) < 65.
For s ≤ 2 there are at most two heavies. With at most one, every
light component has at least three vertices by triangle-freeness and
minimum link degree two. Every light start forces x out. The possible
single heavy loses x and at least two link neighbours, hence all
these starts are closed. This contradicts the eight-start result.
With two heavies both are nines. Starting at either forces x out as
in Floor28. Each heavy has a light neighbour and so Z=L. We must
have e(R)=65 and t=21, attaining 2t=4d+s. Thus every light has
link degree four, with at least two light neighbours. All eight light
starts force x out and are closed, also impossible.

Use [Floor29.py](Floor29.py) with the same procedure as Floor28,
requiring at most 61 removed edges, fewer than eight closed starts,
and the single-start test when d=8 and 61 edges are removed by full
closure. The new constants are A=791993, B=1000000, C=22171 with
pair prices as listed in the script. The aggregate lower bound is

    29A − 20B + 6C(T−M) ≥ 2967797.

The large maxima are −104, −104, −101. At eight and nine,
28,371 and 85,535 assignments require closure and all fail. The
separate exhaustive C++ scoring pass also found no nonnegative row
passing closure. Run `python3 -B Floor29.py` or supply the Round 13
seeds file as its argument. The argument is outside Lean.
