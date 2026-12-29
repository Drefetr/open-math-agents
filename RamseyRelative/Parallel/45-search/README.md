# Round 4 · 45 · Two old changes, with and without a fixed pair

**Keeping a particular successful pair can cost two extra edits even
on a genuine three-deletion walk.** For every sufficiently large exact
safe cap $C$, there is a finite K₄-free noncolourable host on which
every adaptive route deletes the same three independent roots and stops.
For every good terminal signing on **each** side, the same unedited
pair works. One can keep either prescribed vertex and gain three
without edits. Keeping both costs exactly two old changes, attained
by two common bare erasures. The lower bound allows arbitrary contacts
of the third vertex, including both possible contacts to the pair.

This is a **paper theorem**. A related family gives exact price one
by insertion versus two by erasures, even with complete reselection.
Both results hold with the narrow 31 links and, independently at each
root, with any of the four full signed link types. A **finite signed
control** below goes further in another direction. Its only successes
through budget two are mixed, and retaining a specified pair costs
exactly three. It has no walk. The universal two-edit question with
reselection remains open.

## 1. Scope and proof map

A safe set in $G$ contains no bare edge and no triangle. Mark every
edge lying in an ambient triangle once. Freeze these markings. On
$F$ after three actual deletions, a good signing splits every surviving
triangle. A side keeps all bare edges and one sign. It is triangle-free
and every independent set is safe. Each deleted root in the question
has a full ten-edge link on its marked neighbours in $F$. A link
edge of sign $i$ forbids assigning $i$ to both spokes. Require five
edges per sign, inconsistency and consistency after removal of **each**
single clause. The validator allows overlaps among the links. The deleted
roots must be mutually nonadjacent. A gain of $r$ means a triangle-free
graph on $F$ and $r$ new labels with independence at most $C$. Charge
one per changed unordered pair in $F$ relative to the chosen side.
All new incidences are free except when explicitly prescribed.

* [Retention §§1–5](Retention.md) proves the first theorem. Start
  with [Walk](../36-synthesis/Walk.md) at $d=3,g=0$. Add an isolate
  and a four-vertex path to each private layer. The two common new
  vertices complete each local graph to a seven-cycle. Every independent
  set there misses a triple, so the original obstruction to a third
  row still works after any one change. With only one prescribed
  vertex the local graph is a six-vertex path admitting two more
  vertices at the same cap. The layer counts prove the global result.
* [Retention §6](Retention.md) starts afresh at $d=3,g=2$. Omit all
  guards between two cores. A distant pair now permits an insertion
  and a third row obtained from its open neighbourhoods. The
  erasure obstruction survives. This example separates the two
  single-edit models without requiring a mixed optimum.
* [Host §1](Host.md) classifies the signed links by suppressing
  degree-two paths. Nine used variables force the two pentagons.
  Eight give four paths with the same two ends or one of two signed
  subdivisions of $K_4$. [Retention §7](Retention.md) proves the
  lifting claim using separate sender interiors. These proofs use
  the paper existence input in [Forced §1](../../DegreeThree/Forced.md)
  and the selector and switch construction of [31][31]. They do not
  require the finite control or an assumption about its live set.
* [Decision](Decision.md) proves the exact procedure. After the
  **entire** edit, test triangle-freeness and old cap. For independent
  rows disjoint along edges of a triangle-free new graph $L$, the
  maximum with independent new part $I$ is
  $|I|+\alpha(K-\bigcup_{i\in I}R_i)$. This gives the exact three
  trace families of sizes $C,C-1,C-2$ for nonempty $I$. The checker
  uses all of them, including nonextendible sets, on one final graph.
* [Small](Small.md) gives a finite positive theorem. At cap four,
  **every abstract side through ten labels admitting an unedited pair
  admits a reselected triple with at most two changes on that side**.
  All 605 isomorphism types have direct witnesses in [SmallProof.json](SmallProof.json).
  Replay regenerates the domain by vertex extension and 38,258 pair
  deletions, checking isomorphisms by actual bijections. No negative
  answer from the search is used for this theorem.

## 2. A signed separation on ten labels

Use [Mixed.json](Mixed.json), with $C=4$, $F=\{0,\ldots,9\}$ and no
deleted roots. Write strings for sets of individual digits. The
ambient graph consists of the thirteen bare edges
`12 23 04 35 45 16 56 67 38 78 19 49 89`
and the triangle $027$. Give $07,27$ sign zero and $02$ sign one.
The ambient safe cap is four. The validator excludes five directly,
and $0158$ attains four. This signing is fixed throughout.

| Side and choice | Unedited pair | Triple ≤0 | ≤1 | ≤2 | Exact triple price |
|---|---|---|---|---|---|
| 0, reselect | yes | no | no | yes | 2 |
| 0, keep $0158,0369$ nonadjacent | yes | no | no | no | 3 |
| 1, reselect | no | no | no | no | 3 |

[MixedProof.json](MixedProof.json) checks all $1+45+990=1,036$
edit sets in each of the three triple rows, plus the two unedited
pair tests. The following are **all** successful edit sets in those
three rows. Each succeeds only on side zero with reselection. The
last column uses positions in the list of new rows, starting at zero.

| Erase | Insert | One triple of rows | Sole new edge |
|---|---|---|---|
| 16 | 15 | 246, 018, 0369 | 01 |
| 19 | 14 | 018, 259, 0369 | 01 |
| 35 | 34 | 036, 0158, 259 | 02 |
| 38 | 39 | 036, 248, 0158 | 01 |

In each case the insertion alone would close a triangle. Every
successful edit pair has a shared endpoint. In particular, forbidding
mixed changes, testing insertions before erasure or fixing the wrong
pair would each lose **all** successes. The third data row retains
the different unedited pair $036,0158$ with no mutual edge, as checked
in the pair test. At price three erase $16,35$ and insert $25$ on
side zero, using $0158,0369,1346$ with no new edges. On side one
erase $12$ and insert $06,29$, using $1347,257,018$ with new edge
$12$. Both upper witnesses are in the input and checked independently.
The proofs through two alone would give only a strict lower bound.

**A second proof of the fixed-pair lower bound.** Every triangle-free
13-vertex graph at cap four is 4-regular. Indeed six vertices force
a triangle or an independent triple by the three neighbours or
three nonneighbours argument. In a triangle-free nine-vertex graph
with no independent four, degrees are at most three by neighbourhoods
and at least three by applying the six-vertex fact to nonneighbours.
This contradicts parity. Thus on thirteen vertices degrees are at
most four and at least four by the nine-vertex fact. The same proof
rules out order fourteen, so a triple at this cap is impossible for
$N\ge11$ even after arbitrary rewiring.

The two prescribed vertices already have degree four. The third
cannot meet either, so there must be $26-12=14$ old edges. Starting
from 15, budget two allows only one erasure $uv$. Before erasure
the pair extension has degree three just at $2,4$ and four everywhere
else. Neither endpoint may be $2,4$, and the third row must be
$\{2,4,u,v\}$. Its independence requires both endpoints outside
$N(2)\cup N(4)=\{0,1,3,5,7,9\}$ on the old side. This leaves only
$6,8$, which are nonadjacent. This proof also explains why the small
positive theorem requires reselection.

## 3. The exceptional sides at every cap

Both exceptions in [32, Small][32small] have exact free price one
for every $C\ge4$. In fact **every successful unedited pair** there
extends after one erasure keeping its rows and mutual edge bit.

* In $K_{C,C-1}$ each row must hit the larger shore $A$ and so lies
  in $A$. The smaller shore $B$ forces an edge between each pair.
  Three such edges are impossible. For a successful pair the two
  rows are disjoint and nonempty. Choose $x\in A$ avoiding any
  singleton row, and any $y\in B$. Erase $xy$, use $\{x,y\}$ as third
  row and add no further new edges. Mixed old independent sets have
  size at most two. The third row hits the unique top, and together
  with either other row it hits $B$ and every $(C-1)$-subset of $A$.
* For an isolate $u$ plus $K_{C-1,C-1}$ every row must contain $u$
  to hit both tops, so no new edge is possible. Each pair must hit
  both shores jointly. Thus only two rows are possible, one meeting
  each shore. Pick $x,y$ on opposite shores, avoiding the unique
  contact there if that shore has only one row contact. Erase $xy$
  and use third row $\{u,x,y\}$. Old independent sets using both
  shores have size at most three and contain $x,y$. All new rows
  hit the tops and each pair hits both shores and the isolate.
  Together the rows cover at least two points on each shore and the isolate. This
  hits every required lower, including $\{x,y\}$ when $C=4$.

For existence of the starting pairs use two distinct singletons in
$A$ with an edge in the first case, and $u$ plus one endpoint each
of an old edge in the second. At cap four the census also checks
deleting one edge from each exception and joining the isolate to
one vertex. All three perturbations already admit an unedited triple.

## 4. Interface and replay

Run from `RamseyRelative/Parallel/45-search/` in a clean checkout.
The programs use Python 3.10+ and the standard library. No overlay,
historical fetch, solver, compiled module or network connection is
needed. The combined script uses Bash and GNU coreutils.

~~~bash
tmp=$(mktemp -d)
python3 -B verify.py Mixed.json MixedProof.json --census
python3 -B search.py Mixed.json --census > "$tmp/proof"
cmp MixedProof.json "$tmp/proof"
python3 -B suite.py --check SuiteProof.json
python3 -B small.py --check SmallProof.json
bash replay.sh > "$tmp/run"
diff -u Replay.txt "$tmp/run"
~~~

For an individual side the following gives the repeated-row control.
For a raw host use [Host §2](Host.md) and put the raw object under
the key `host` for the combined run. Each program takes the
same input independently. See [Decision §§2–3](Decision.md) for
options and certificate semantics.

~~~bash
echo '{"side":{"n":6,"cap":4,"edges":[[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5]]},"keep":[{"rows":[15,15],"L":0}]}' > "$tmp/side"
python3 -B search.py "$tmp/side" > "$tmp/result"
python3 -B verify.py "$tmp/side" "$tmp/result"
python3 -B -c 'import json; print(json.dumps(json.load(open("Mixed.json"))["host"]))' > "$tmp/host"
python3 -B host.py "$tmp/host"
~~~

The two equal rows above complete $K_{4,2}$ to $K_{4,4}$. The 15
eligible third rows all lie on the larger old shore and are nonempty.
No new edge is possible under retention and each triple misses the
same nonextendible lower $45$. The table proves all 15 failures.

[Replay.txt](Replay.txt) contains the counts, witness lists, corruption
transcript and regeneration results. The initial rows display exact
classes in order `0 E I EE EI II`, cumulative answers at budgets
0,1,2 and the price. In [suite.py](suite.py) the nine abstract inputs
and Mixed use full censuses. The four three-root cones with overlapping
links use one witness per successful test. All cones pass the static
tests, and their actual colourability rules out a walk. The cones
and Mixed remain controls.

| Scope | Counts |
|---|---|
| Control suite | 14 inputs, 19 sides, 9,607 checked branches, 0 unknowns |
| Old graph checks | 7,415 triangle witnesses, 1,062 cap violations, 1,130 valid cases |
| Valid cases | 62,992 independent masks, 20,747 eligible rows, 87 failed prescriptions |
| Negative tables | 308 tables, 15,610 row tuples, 15 explicit lower obstructions |
| Separate cap-four proof | 605 witnesses, 10,043 eligible rows on the witnessed graphs, 0 unknowns |

Counts include the same old edit in different tests when applicable.
A direct witness outside a census counts as one checked branch.
The 11-label induced part of [31, Two][31two]'s 13-point switch
admits a pair and fails through two, consistent with the order bound
in §2. The full switch has no pair. [local.py](local.py) also checks
all 8,192 switch masks against the two pure-state lists, the local
path and cycle of the retention proof, and the class projections of
[32, TwoEdits][32two] and Walk with five labels. For zero or one cross
erasure and two free labels, all 218 surviving projection triples
before the common-singleton test repeat a singleton on one side.
With no free labels the only projections avoiding singletons through
two cross erasures use reciprocal edits on two labels. These checks
concern the indicated masks and projections only.

[audit.py](audit.py) corrupts the certificates, including a false
negative leaf, missing mixed branch, bad pair cost, illegal old
triangle and false upper bound. It tests stale traces and two
individually legal insertions forming a triangle together. A separate
deliberate cutoff gives 20 unknown tests and verifier exit 2. This
cutoff is outside the complete counts. [host_tests.py](host_tests.py)
exercises the full-link checks, live-set computation and both stopping
branches. The latter route tests use graphs containing $K_4$ only
inside the route engine. No finite genuine walk is claimed for them.

Replayed with CPython 3.12.16, a 512 MiB virtual-memory limit and
60 seconds per invoked Python command, about nine seconds total.
Interrupted or missing cases are unknown. These are paper proofs
and finite independently replayed computations. There is **no new
kernel-checked result**. The scoring and stopping rules are read
from the existing [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
recursion. Its proofs and numerical inputs are unchanged.

## 5. Hand-off and provenance

The first open implication is for a genuine walk as in §1, on the
specified signing. Given a successful unedited pair on at least one
side, must **one whole side** admit a gain of three within two old
changes, allowing every new incidence to be reselected? The first
family separates keeping one prescribed pair from this question.
It does not rule out keeping *some* successful pair. The mixed-only
example cannot be promoted to a live refutation. A future negative
certificate needs both complete free refutations and the actual
walk, and a price of three additionally needs a three-change witness.
None of these edit restrictions governs the unrestricted comparison
in [Live §1](../../Traces/Live.md).

For synthesis, use the two paper price separations and the four
link types with the indicated quantifiers. Keep the mixed-only
census and the 605-type theorem in the finite column. Future inputs
can start with the raw signed-host check, then the pair and six
classes on both sides. Look for failure even after replacing one
of the successful rows, and include shared-endpoint moves.

The refreshed source `research/rr-36-synthesis` was exactly
`382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, with no changes
from the supplied reference. Git transport failed certificate
verification. The GitHub connector supplied an isolated sparse copy
at that SHA and created the previously absent branch
`research/rr-45-search` there. Historical reads were separate,
with the fetched blobs checked against the [ledger](../36-synthesis/Sources.json).
The procedures here are standalone. [33][33] informed the certificate
conventions. No existing certificates, imports or endpoints were edited.

[31]: https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md
[31two]: https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/Two.md
[32small]: https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/Small.md
[32two]: https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md
[33]: https://github.com/Drefetr/open-math-agents/tree/f6ef49aef8c2686b0facf1094caf7ea4e99ef036/RamseyRelative/Parallel/33-search
