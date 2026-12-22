# A common vertex of all minimal obstructions through excess 40

**Lemma.** Let the active order be at most 34 and write J for either the
marked graph induced on the active support or the union of the minimal
obstructions themselves. If its excess over eight is at most 40, some
active vertex belongs to **every** minimal obstruction. It is enough to
delete this one vertex to obtain a good colouring. The same statement
holds on each inherited restriction in the same host.

Use the project hypotheses including minimum critical degree eight, minimum
embedded order 24, strict density from Order67Lower30, the light-edge and
nine-link tests, and the order-24 lower edge bound in
[the transfer note](../../critical_transfer/Order24.md).
Only the weak consequence that a 24-vertex core has more than 103 edges
is needed. This last input is used at ten lost vertices. The other cases
do not require it.

## Comparing different first choices

Assume that every active deletion leaves a nonempty union. For each active
x separately, let C(x) consist of those vertices lost from the active
support on deletion of x, including x itself. Equivalently y belongs to
C(x) if every witness containing y also contains x. Consequently
y in C(x) implies C(y) is contained in C(x). This transitivity compares
different experiments without identifying their terminal graphs.

Fix one experiment. Put c equal to the number lost, s equal to the sum
of their original excess degrees in J, and m equal to their induced edge
count. The excess drop is at least
$$
8c+2s-2m .
$$
The new J is contained in the old J on surviving vertices, which is
enough even for recomputation of the edge union. A surviving witness has
excess at least 14. Thus the displayed expression is at most 26 and
c is at most ten. An eight is called light. A witness at a light includes
its entire star. Thus the light neighbours of a lost vertex all disappear.

We first prove c at most four in every experiment.

* At c=10 the survivor has order 24, hence excess at least 16. This
  contradicts the drop of at least 26 from Loss38.py.
* At c=6,7,8,9, let a count the nonlights lost. Except at (9,1), the
  same finite method gives m at most 4c+a−14, so the drop is at least
  28. Collapse.py replays 17 integer checks with the exact records
  and inequalities in Upper40.md and Upper32.md. At a light the
  eight positions and all chords incident to its light neighbours
  occur in a common witness. Thus those checks also apply to the
  critical edge union.
* At (9,1) the eight lights have at most 16 edges. A triangle would
  give at most three internal edges plus five incidences to the other
  lights plus six edges on the remaining five, by the light diamond
  prohibition. Indeed five lights span at most six edges, by the same
  triangle argument or Mantel. With no triangle, equality at 16
  requires the balanced complete bipartite graph. To reach the required
  m at least 24, the one nonlight must be a nine adjacent to all eight
  lights in this equality case. The ninth position of its link can
  meet only an independent subset of that complete bipartite graph,
  so the link is bipartite. This is impossible since a witnessing
  critical link is nonbipartite and is contained in it.
* At c=5 the bound m at most eight and the preceding five-light
  estimate force s=1 and m=8. The two missing pairs are disjoint
  by K₄-freeness. The single nonlight is the universal vertex, since
  otherwise the four lights give a diamond. Thus the lights form a
  four-cycle. Any nonlight touching this cycle forces all four out
  on deletion. The cases already treated show it too must be universal
  to the cycle. Every light there has six such neighbours, so either
  end of a cycle edge has six common neighbours with the other end.
  This exceeds the light-edge cap three.

## Designations and the path obstruction

Have each light designate all eight neighbours, and each nine designate
four forcing neighbours by NineLoss.py. A designation from y to x means
y belongs to C(x). At a nine that remains active after a neighbour
deletion the other eight spokes all occur in the new witness. Thus the
nine-link test applies with either choice of J.

No light or nine can receive three designations. Otherwise its lost set
has size four, and it designates some vertex outside that set, making
the latter vertex's lost set have size at least five by transitivity.
At a vertex of degree at least ten receiving three designations the
lost set has size four and m is at most five. The drop bound forces
s=2 and m=5. Hence the vertex is a ten and the other three are lights
forming a path, each adjacent to the ten.

Let y be the middle light of this path. It has six neighbours other than
the ends. These all have degree at least nine, since every light adjacent
to y would be lost with the ten. Deleting any one of the six forces the
entire path out, and no further vertices can disappear. To have drop at
most 26, at least four edges must lie among these four lost vertices.
Thus each of the six sees at least one end of the path. The ten sees
both. The two light path edges therefore have at least seven common
neighbours counted with multiplicity, whereas each has at most three.
This eliminates the last possibility for three incoming designations.

With t active vertices and excess e, at least 8t−4e designations are
sent. At t≥27 this exceeds 2t. At t=25,26 each deletion loses at most
t−24 vertices, so at most t−25 designations can arrive per vertex,
again insufficient. At t=24 the order bound alone gives termination.
This proves the lemma.

## 33 original highs

Use the H-preserving completion of Upper33.md and the induced J.
Upper40.md left only 47 triples at e=40, all with t≥28. A terminating
deletion has shifted cost including terminal loss at most
$$
K=\max_{0\le q\le y\le5,\ y-q\le D-e}(546+102y-58q).
$$
Indeed each active vertex has q equal to its induced excess degree and
y equal to its bare deficit. This yields 766 for D=e and at most 1056
otherwise. Use the smaller of K and the earlier loss L. Only the
weighted objective changes, by three times the loss difference. The
all-high comparison is an independent necessary inequality.

Run Upper33.py and Upper40.py first, then run
`python3 -B Collapse.py`. Applying the e34t27 price to the 812 cuts
at t=28 through 34 gives largest corrected numerator −53,850,219,319
at scale 100,000,000. Collapse.csv records them. This excludes e=40
and gives **E ≤ e ≤ 32** at 33 original highs in the noncolourable
branch. No assumption about the pure degrees of the original host was used.
