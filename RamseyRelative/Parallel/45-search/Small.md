# The pair implication through ten old vertices at cap four

**Finite theorem.** Let $H$ be any simple graph on $0\le n\le10$ labels
admitting a triangle-free extension on two more labels with independence
number at most four, with $H$ induced. Then on this very side there
is a triangle-free extension by three at cap four with at most two
old pairs changed. The rows and new edges may be reselected.
For $n\le8$ at most one erasure suffices, and for $n\le6$ no edit is needed.

In particular, under the question's hypotheses with $C=4$ and
$N\le10$, choose any sign satisfying the pair premise. The conclusion
holds on that sign without using any information about the other side,
the links or the walk. The theorem does not prescribe retention of the
given pair. The signed control in [README.md](README.md) attains the
two-edit budget. No conclusion about genuine hosts requiring that
budget follows from a control.

## Proof by exhaustive construction

1. Generate representatives of **all** triangle-free graphs of
   independence number at most four, starting at the empty graph and
   continuing through order twelve. Given a graph on $m$ labels, enumerate
   independent sets by processing labels in increasing order. Keep all
   previously constructed sets, adjoining each new label also to every
   set missing its neighbours. Extend the graph by one vertex in every
   independent row meeting every independent four-set. Independence of
   the row excludes exactly the triangles using the new vertex. Hitting
   the four-sets excludes exactly the independent five-sets using it.
   Deleting any one vertex preserves both restrictions, so induction
   gives coverage.
2. At each order group candidates by the multiset of vertex colours,
   each colour consisting of the degree and the sorted degrees of the
   neighbours. Within a group, discard a graph only on finding a
   colour-preserving bijection preserving both adjacency and nonadjacency.
   The recursive comparison tries all unused candidates of the right
   colour against all already matched vertices. The colour restriction
   is invariant under isomorphism. Keeping any one representative
   suffices since a relabelling transports every added row and edit.
3. For $m=n+2$ delete each unordered pair of vertices from every
   representative, again identifying isomorphic results. This gives
   exactly the desired premise. Every candidate comes with the two
   deleted vertices as a pair extension. Conversely, any successful
   unedited pair supplies one of the order-$m$ graphs with a distinguished
   unordered pair. All images of this pair were tried. This step avoids
   discarding any side on the basis of a failed search for a pair.
4. Check one explicit successful triple for **every** resulting side
   type. Rebuild the edited graph and all its independent sets, and
   check the actual new graph, the three independent rows, disjointness
   across each new edge and every nonempty independent new subset by
   [verify.py](verify.py). For a subset of size $j$, it suffices and
   is necessary to hit all independent $(5-j)$-sets of the edited old
   graph. The empty subset is covered by the old cap check. All the
   checks pass with the edit costs below. Transport each checked graph
   back to the original labels. This proves the finite assertion.

The proof uses the positive triples alone. The generator's other
answers and any failures it encounters while looking for a witness
are immaterial. The columns record the witnesses supplied in this run,
without asserting minimal costs. There is no Lean result here.

## Replay

Run in this directory with Python 3.10 or later and the standard
library. The first command checks the published certificate.
The remaining commands demonstrate separate generation and replay.

```sh
python3 -B small.py --check SmallProof.json
p=$(mktemp)
python3 -B small.py --emit > "$p"
python3 -B small.py --check "$p"
rm -- "$p"
```

The temporary JSON is a list of pairs `[class, witness]` ordered first by
$n$, then by first occurrence in the deterministic enumeration above.
Replay rebuilds both the full premise domain and all edited graphs.
It imports no search module. The generation process uses
`search.search_side` to obtain direct witnesses. The two processes
share the graph enumeration in [small.py](small.py). Its correctness
is the induction and explicit isomorphism check above. Missing witnesses
are an error. Interrupted runs establish no universal result.

```text
triangle-free types at cap 4, orders 0..12: 1 1 2 3 7 13 32 71 179 290 313 105 12
pair deletions: 38258
n sides 0 E I EE EI II
0 1 1 0 0 0 0 0
1 1 1 0 0 0 0 0
2 2 2 0 0 0 0 0
3 3 3 0 0 0 0 0
4 7 7 0 0 0 0 0
5 13 13 0 0 0 0 0
6 32 32 0 0 0 0 0
7 71 69 2 0 0 0 0
8 169 150 19 0 0 0 0
9 230 93 95 31 5 5 1
10 76 7 25 24 5 12 3
eligible rows across witnessed old graphs: 10043
verified 605 positive witnesses
```

Here `E` means an erasure and `I` an insertion. The row count sums the
numbers of independent rows meeting all tops in the 605 final old
graphs, counting each witnessed graph once per input. There were zero
unknowns. With CPython 3.12.16 and a 60-second limit per process,
emission and checking took about 4.5 and 2.5 seconds, with peak resident
memory about 13 MiB and a 26,944-byte proof list. No internal cutoff or
external graph catalogue is used.
