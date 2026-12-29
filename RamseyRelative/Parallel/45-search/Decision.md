# Exact decisions and the rr45-v1 format

## 1. Mathematical contract

Fix one triangle-free graph $H$ on the $N$ old labels $F$, with
$\alpha(H)\le C$ and $C\ge4$. All graphs are simple. Test an unedited
gain of two, then a gain of three under each exact edit class. The
precondition for a prescribed pair is that its two actual rows and
edge bit already work unedited. Retention keeps precisely those data
and leaves every contact at the third vertex free.

Let $E$ be the erased edges and $A$ the inserted nonedges of $H$.
The old graph is $K=(H-E)+A$. Enumerate every choice with
$|E|+|A|\le2$. These are exactly the possible final graphs since
toggling the same pair twice cancels. With $p=\binom{N}{2}$ there
are $1+p+\binom p2$ choices. In the mixed class the erasure and
insertion are specified together. No intermediate requirement is used.

For fixed new rows the necessary erasures include every edge of $H$
within any row, and they must hit every triangle in $H+A$. An
insertion within a row is impossible. These conditions are sufficient
for the old graph and the rows to be triangle-free individually and
on each one-new-vertex restriction. Indeed every old triangle survives
exactly if missed by $E$, and any triangle with one new vertex uses an
internal row edge. Multiple triangles may be paid by the same erasure.
Two insertions may complete a triangle jointly. The programs simply
test $K$ itself, then enumerate its independent rows. For a fixed
new graph $L$, row disjointness along its edges and triangle-freeness
of $L$ complete the triangle test.

For each independent $I$ in $L$, the largest independent set with
that new part has size
$$
 |I|+\alpha\left(K\left[F\setminus\bigcup_{i\in I}R_i\right]\right).
$$
This is attained by any maximum in the displayed old restriction. The
empty case first tests $\alpha(K)\le C$. For nonempty $I$ the union
must hit every independent $(C+1-|I|)$-set of $K$. No extendibility
to larger sets is required. All three ranks are computed afresh in
the **same** graph. This is the full-label case of
[Joint §§1–2](../../Traces/Joint.md), with the old edits explicit.

Keep every independent row hitting all the $C$-sets. Two rows
force a new edge if their union misses a $(C-1)$-set. Reject a
forced edge with intersecting rows or a forced triangle. For a fixed
pair also enforce its given edge or nonedge, rejecting conflicting
conditions. With two labels these tests suffice. With three, take
the required edges if nonempty. This excludes selection of all
three new vertices. With none required, any one permissible edge
suffices. Only when all edges are unavailable must the three rows
jointly hit every $(C-2)$-set. This proves the generator rule of
[32 §1](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md)
also in the fixed case. Repetitions are allowed, including of an
empty row. Permuting the new labels and transporting $L$ lets us
use nondecreasing row indices for the free tests. With a prescription
the actual first two positions are fixed and every third row is
tried. No symmetries of the old graph are assumed.

## 2. Input and answers

Use a JSON object with exactly one of the following.

* `side` is an object with integer fields `n` and `cap`, and `edges`
  listing distinct pairs $[u,v]$ with $0\le u<v<n$. Here $n=N$.
* `host` is a raw signed-host object as in [Host §2](Host.md).
  Its $n$ is the ambient order. Replay repeats the entire validation
  including the actual adaptive choices if supplied. There is no
  accepted field for an asserted side, marking or live set.

Optional fields are arrays indexed by side, of length one for a
standalone graph or two in sign order for a host. Use JSON null for
an unused slot.

| Field | Value at that side |
|---|---|
| `keep` | An unedited pair given by `{"rows":[a,b],"L":e}` |
| `three` | A direct successful triple with exactly three old changes |
| `keep_three` | Such a triple retaining the specified pair |

Row and trace masks are nonnegative integers with bit $v$ for label
$v$. The graph integer has bits for pairs $01,02,12$ in that order.
For the pair only bit 0 exists. A direct witness contains `rows`,
`L` and `edit`, the last a list of distinct toggled pairs. Its
cost is the length of the list. Three-edit witnesses are checked
directly by replay, outside the search ball. In the absence of a
checked upper bound the answer to an exhaustive failure is only
$>2$. A retained witness is also a free witness.

The output of replay includes exact classes in the order
`0 E I EE EI II` for no change, one erasure, one insertion, two
erasures, one of each and two insertions. The three budget characters
are the cumulative disjunctions through zero, one and two changes.
`+` means a checked success, `-` a complete refutation and
`?` an unresolved decision. An empty class is negative. The top
level takes the disjunction across whole sides. A genuine negative
instance for the fixed-signing question needs host validation with
walk, a positive pair and negative free triples through two on both
sides. A fixed-pair failure cannot stand in for this.

The generator's `--limit M` counts old graphs per test. Omitting
it imposes no internal branch limit. Zero gives no branches. An
unfinished class is reported unknown, discarding any partial list.
The host CLI has its own separate node limit. Depth exhaustion,
process interruption or resource exhaustion supplies no refutation.
The verifier exits 2 on unknown, 1 on invalid certificates and 0 on
complete replay. The unknown count is over unresolved tests when
a test report is available. A wholly unresolved file is a single
unknown with no decisions.

## 3. Certificates

The header contains `format` equal to `rr45-v1`, the `mode`
(abstract, control or genuine) and the ordered `sides` array.
Each side must give `pair` and all six `free/class` decisions,
plus all six `keep/class` decisions exactly when prescribed.
Each decision is a direct witness or a complete list, or the string
`?` for unknown. A whole-file unknown is also allowed.
The census option insists on complete lists even for positives.

Within each class order the pairs lexicographically with old edges
before nonedges, then take combinations in this order. A complete
list supplies one leaf for each edit set, including the empty edit in
the pair and unedited tests. Replay rebuilds these lists from all
unordered pairs. At each position it checks one of the following.

1. A direct witness at precisely that edit set. Reconstruct the
   triangle-free old graph and all its independent subsets. Check the
   actual rows, edge constraints and all independent new masks directly.
2. A negative integer whose absolute value is a mask of three old
   labels inducing a triangle after editing.
3. A positive integer masking an independent $(C+1)$-set after editing.
4. The string `fixed` if the old graph passes but the fixed pair
   no longer works. Any triple retaining the pair would restrict to
   a working pair, so this prune is necessary.
5. A table $[R,M,D]$ for a valid old graph. $R$ is the sorted list
   of all eligible rows. $M_i$ is the bitset of all $j\ge i$ such
   that $R_i,R_j$ force an edge, including $j=i$ when applicable.
   The checker recomputes every entry. For each tuple in the order
   of §1, try **both** graphs on two labels or **all seven**
   triangle-free graphs on three. Enforce any prescribed edge bit,
   disjointness and every forced edge. A surviving pair or any
   surviving graph with an edge invalidates the negative proof. For
   each surviving edgeless triple, $D$ must contain in order
   $[i,j,k,t]$ with that tuple of row indices and an independent
   $(C-2)$-set $t$ missing all three rows. No extra entries are allowed.

This exhausts every possible solution. The generator grows independent
sets recursively and intersects lists of missed traces by bitsets.
The verifier grows the family by successive prefixes, recomputes
unions against the actual families and expands the labelled site
graphs. It shares input parsing and the standalone signed-host validator
with the generator and imports none of its search code.

The search is for small inputs. A valid old graph can have up to
$2^N$ independent sets. With $r$ eligible rows there are
$\binom{r+2}{3}$ free triples with repetition and $r$ possible
third rows for a prescribed pair. The verifier also materialises
the old edit domain. No asymptotic speedup or finite coverage of a
full sender construction is claimed.
