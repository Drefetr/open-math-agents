# Five excess units on an eleven-position obstruction

Use the embedded order-24 setting, the old link catalogue, the ten-position
exclusion in [J.md](J.md) and the original eleven-vertex orientation census
from `order67_exclude45`. Let X be a subset of the neighbourhood of v in Q. Let W
consist of eleven nonneighbours of v other than v. Suppose the prescription of blue
on all edges of X fails to extend to a good colouring on X together with W.

Then **2e(W) + e(W,X) ≥ 93**. At least five units of degree excess above
eight remain among W after deletion of all the other vertices. This result
supplements [the order-25 proof](RoundTwo.md), which only needs the
weaker bound of 88 in this step.

Keep the edges inside X and pass to an edge-minimal failure H, deleting any
other edges as necessary. The argument in J.md applies to subgraphs with
the same all-blue convention. In the exceptional ten-position graph the
six originals must still have degree ten in the subgraph by the same
spoke argument, hence in Q as well. Consequently all eleven vertices of W
remain necessary in H. Each sees an edge of H[X], for otherwise moving it
into the blue prescription would leave a failure on ten.

All subsequent adjacencies in this proof refer to H. Write B for H[W].
For each x in X call its neighbours in W a row. A nonempty row has at most
seven vertices since x belongs to an original neighbourhood in Q, sees
its root and at least two positions there, and W is
outside that neighbourhood and its root. Each row is triangle-free. No row has an
isolated vertex w. Otherwise all triangles through xw use an edge of X,
and restoring xw in red after deleting it is always possible.

The link at any w in W is triangle-free, has minimum degree two by edge
minimality and has at least two uncut edges in every cut by the usual
spoke extension after deleting w. Thus its order is eight through ten.
It has maximum degree at most five and at most sixteen edges as a
subgraph of the original Q link. These are among the catalogue links
in links19.txt. For completeness, the source in
`order67_exchange45/link9.py` and `order67_exclude43/links10.py` uses
the triangle-free graph censuses, minimum degree two and the cut
condition, adding the degree cap five at ten. The ten-edge minimum
also follows directly from the cut and minimum degree tests on the
catalogue. No degree-labelled restrictions on Q are imposed on H.
Each w has at least two neighbours in B, since it sees two adjacent
members of X that each need a neighbour in B at w and cannot share one.

## Check on B

The head rule in [Path17.md](Path17.md), with X playing the all-blue
side and no pivot, would give an extension whenever B has a conflict-free
orientation. Therefore B has a labelling among the 1,001 inherited
exceptions. Directly exclude those containing a complete tripartite
graph with three vertices in each part, impossible in Q. This leaves
641 labelled cases. For a head choice producing a good colouring of
B and having just one possible conflict set F, some row contains F.
Indeed all other blue edges with both heads defined have a triangle in
their four positions. A row containing any of those would violate
triangle-freeness. The supplied head words use letters a through k for
targets and a dash for no head. The independent Python check reconstructs
both colours and verifies the four-set demands. They need not exhaust
the possible orientations.

Assume that H has at most 92 incidences at W. The number of contacts into
X is at most 92 minus twice the size of B in edges. For each w enumerate
every possible link as above and every placement of its neighbours in B
giving their correct induced graph. A sorted list of degrees and adjacent
degrees only expedites this lookup. On the remaining positions require
an edge and require each position to see an internal neighbour. Prescribing
their internal edges blue must leave at least one colouring of the link
blocking the spokes, since H minus w admits an extension. The code tests
this exactly by enumerating all spoke assignments as in TenPrecolour.

At w retain the multiset of intersections between the rows through w
and its B-neighbourhood. It is read directly from those remaining link
positions. Its size counts the contacts at w. Apply the following
necessary tests.

* A row through w must offer exactly the intersection recorded for it.
  Conversely every record of a retained multiset needs an offering row.
* Across an edge wz the number of entries at w containing z matches the
  number at z containing w.
* Every demanded four-set has an offering row. At each w in that set,
  its neighbours within the set are contained in one multiset entry.
  Also the number of demands containing w cannot exceed the number of
  entries times the largest number of those demands covered by one row.
* The sum of the minimum possible multiset sizes cannot exceed the
  contact budget. Test each individual choice against the other minima.

Iterating these deletions retains every realisation. No case survives.
Restoring the dropped edges of H can only increase the incidence sum,
proving the bound. In the enlarged prescription of TenPrecolour at
w=11 one can now take g=5 in both inequalities. This uses no extra
assumption on the distribution of nines and tens.

## Replay

Use Python 3.10 or later, C++17 and enabled assertions. From the
critical_transfer directory run

```bash
set -eu
d=$(mktemp -d)
python3 -B elevenHeads.py ../../order67_exclude45/residual11_exc.txt "$d/demands"
g++ -O3 -std=c++17 eleven.cpp -o "$d/eleven"
"$d/eleven" "$d/demands"
```

The exact head witness checks are separate from the link propagation.
The inherited graph censuses remain external proof inputs.
