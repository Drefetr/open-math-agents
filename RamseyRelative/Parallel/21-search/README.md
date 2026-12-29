# A single contact at t separates the two xv tests

**The separation is for one ordered orientation.** On a connected signed
example with singleton $E$ on both signs, delete $xv$ and keep the original
ordered anchors. Every valid repair needs $T\ne\varnothing$, even with $Y$
free. There is a repair with $Y=\varnothing$ and $T=E$. Reversing the
anchors already makes the two-empty-row test succeed.

More generally, for every $q\ge0$ there is such a host with
$N=160+2q$ and $C=50+q$. On the bad orientation, **exactly $2^{q+1}$
individual near-set requirements form the unique minimal infeasible
subfamily of hit requirements**, keeping the row domains, triangle
constraints, anchors and $T=\varnothing$ fixed. Each one can be the
only missed requirement, even with $Y=\varnothing$. This gives a
lower bound for refutations by selecting original trace requirements.
It says nothing about the length of a proof using a structural argument.

In the whole family, both signs pass the free direct test, each of the
nine independence-three tests and unchanged-side extension. All eight
ordered orientations pass the five-free-row edit and exactly seven pass
the two-empty-row edit. Thus this leaves open both universal empty-row
sufficiency **after existential choice** and universal free direct repair.
There is no negative result here over all signings, all live routes,
or arbitrary triangle-free site graphs.

## Setting

Use [Split](../../Alternating/Split.md), [Seven §1](../../Private/Seven.md)
and [Batches §§4–5](../12-synthesis/Batches.md). The finite K₄-free
ambient graph has no safe set larger than $C\ge4$. Safety forbids bare
edges and triangles. Edges in any ambient triangle are marked, even
through a nonterminal vertex. A signing on the marked terminal edges
splits each surviving triangle. Each side $H$ retains its sign and all
terminal bare edges. The root has just one bare neighbour $p$ and four
marked neighbours in the terminal set, with an induced alternating
four-cycle on the latter. Delete these six labels to get the common
set $P$. Work separately with each $J=H[P]$.

Every independent set in $H$ is ambient-safe. Adding the root to an
independent set in $J$ gives $\alpha(J)\le b=C-1$. Tops, nears and lower
traces are **all** independent sets of sizes $b,C-2,C-3$ in that $J$.
Write $X,X'$ for one ordered pair of original shore rows and $E$ for
the row at $p$. Each original link row is independent and hits every
top. Each shore union hits every near. These facts are checked again
before search. No hit is assumed for a changed row.

The examples in the theorem have a bipartite top transversal outside
each of the four shore unions and no independent one there. In fact
the four minima are two. The argument uses neither saturation nor
criticality. The bare neighbour has degree two in both sides.
Only the specified signing and the specified terminal set are used.

## A finite seed and the obstruction

The seed is [inputs/pair.json](inputs/pair.json), all labels terminal.
The root is 0, $p=1$, and the shores are $(2,3),(4,5)$. It has 1,377
bare edges, 254 marked edges and 230 triangles. Its cap is exactly 50.
The upper bound uses all 160 labels. The root plus a top attains it.
Both exteriors are connected. On either sign $E=\{60\}$.

| Sign | Tops | Nears | Lower traces | Independent 50-sets in the whole side |
| --- | ---: | ---: | ---: | ---: |
| 0 | 8 | 426 | 11,310 | 46 |
| 1 | 12 | 658 | 18,314 | 52 |

Here and below, assertions about this finite seed are exhaustive computer
checks. [check.py](check.py) checks the specific witnesses as well as
the general [proof file](proofs/pair.json). In particular, every top
meets the edge $157,158$. For either shore on either sign there are
two tops whose projections off that shore are the singletons $\{157\}$
and $\{158\}$. This certifies both outside assertions.

Choose **sign 0, shore 0, order 1**, so $x$ has the row of 3 and $z$
that of 2. This is key `0/0/1/empty`. Put

$$
\begin{aligned}
R=X'&=\{6,7,8,9,26,27,28,29,30,32,34,41\}\cup[60,86],\\
L&=[87,94]\cup\{158\},\qquad M=[95,102]\cup\{157\}.
\end{aligned}
$$

Intervals are inclusive. The two independent near sets $R\cup L$ and
$R\cup M$ miss $X$. All 81 edges across $L,M$ are present in $J$.
This is also a general obstruction whenever two nears missing $X$
have projections off $X'$ complete to one another.

Indeed, after deleting $xv$, the sites $x,v,t$ are independent.
With $T=\varnothing$ the row $V$ must hit both nears. It avoids $R$
because $zv$ remains, so must meet both $L$ and $M$. This is impossible
for an independent row. No condition on $Y$ entered.

Here are explicit rows, with those same anchors and $Y=\varnothing$.
In all three lines $U=\{6,51\}$ and $W=\{6,28\}$.

| $V$ | $T$ | Complete list of missed (site set, trace) requirements |
| --- | --- | --- |
| $\{11,53,157\}$ | $\varnothing$ | $(xvt,R\cup L)$ |
| $\{11,53,158\}$ | $\varnothing$ | $(xvt,R\cup M)$ |
| $\{11,53,157\}$ | $\{60\}$ | none |

Each line passes all triangle tests. The last line proves that the
minimum size of $T$ is exactly one. The first two show why discarding
even one of the displayed demands would give the wrong answer.
This obstruction is at the near rank, before any lower test.
The opposite anchor order on the same sign and shore passes with both
empty. The other six orders do too.

### How the seed was built

The explicit edge and sign lists define the construction, with no
random seed or external input needed. To locate its parts, labels 0–59
carry the 09 core. Labels 60–74 are bare contacts of 2 with additional
neighbours in the old graph. For the six old labels $14,15,16,17,38,4$
in order, the two new contacts of 2 at $75+2i,76+2i$ form sign-0
edges to the corresponding old label. Each of the two contacts and
that old label see respectively $87+i,95+i$ in sign 1. These triangles
let the two near sets use the new contacts without admitting the
opposite-sign neighbours freely in an ambient safe set.

The two groups 103–129 and 130–156 are bare contacts of 3 and 5,
respectively. Their cross edges and edges into 60–102 were selected to
allow old tops extended by one full group while suppressing large
mixed safe sets. Labels 157 and 158 complete the two nine-point
classes. The final label 159 sees
$10,16,17,18,19,30,32,34,41,47,48,52,53,54$. It lies in neither
displayed near set nor in the singleton-projection tops. It will
connect all further pairs. The certification uses the final ambient
graph, including the new cross edges, from scratch.

## Paper proof of the family from the checked seed

Use [pairs.py](pairs.py). Add $q$ disjoint pairs $a_i,b_i$ with labels
$160+2i,161+2i$, retaining all old edges and adding just $a_i b_i$
and $159a_i$ for each $0\le i<q$. These edges are bare, there are no
new triangles, and the original signing still applies. Both exteriors
stay connected. The old part of a safe set has size at most 50 and
the pairs contribute at most $q$. Each old top projecting to one of the
two singletons avoids 159 and can take one endpoint of every pair.
Adding the root proves equality in the new cap.

Every new top uses an old top and one endpoint per pair. Hence
$\{157,158\}$ still works outside all four shores. If an independent
outside set hit all new tops, choose in each pair an endpoint it omits.
Use those same choices to extend each of the two singleton-projection
tops. The transversal would need both 157 and 158. This verifies the
outside hypotheses independently on each sign.

Let $D$ range over all $2^q$ choices of one endpoint per pair. Consider
the following requirements on the fixed bad orientation, all with site
part $xvt$.

$$
            R\cup L\cup D, \qquad R\cup M\cup D .
$$

They are nears since the old portions omit 159. Given any independent
$V$, choose $D$ avoiding it. If $T$ is empty, the two corresponding
requirements again force $V$ into both complete opposite parts.

For necessity of **every** requirement, choose the first or second
line of the witness table for its old portion. Enlarge $V$ by all
pair endpoints opposite the chosen $D$. This is independent since
$159\notin V$, and no other row uses the new labels. The old graph
with the seven sites has exactly one independent 51-set, as every
such set is a missed requirement and the table gives exactly one.
It therefore has no larger independent set. An independent set of
size $51+q$ in the new construction must use that very 51-set plus
one point per pair. The old set includes $v$, forcing exactly $D$.
Thus **the chosen requirement is the only miss in the entire system**.
Any infeasible selection of original hit requirements must include it.
This proves the claim even if $Y$ is allowed to vary.

Finally, carry over any successful seven rows, with no new contacts.
The extra pairs contribute at most $q$ to an independent set. The
same proof works for a new vertex extending a whole old side. Hence
all the positive seed results lift, including the third line of the
table. These arguments only bound independence in the output graphs.

## What is decided

For any triangle-free site graph require independent rows and disjointness
on each site edge. These exclude respectively triangles with one or two
sites. Enumerate all independent site subsets $I$, including the empty
set and singletons. For each require a hit by the row union on every
independent set in $J$ of size $C+1-|I|$. A failure supplies $C+1$
independent vertices, and conversely any such set splits this way.
The first two sizes are vacuous by the checked exterior rank. Here
$|I|\le4$ and $C\ge4$. This works for changed anchors, overlaps,
and empty rows. A success gives order $|P|+7=N+1$ with $J$ induced.

* `direct` frees all seven rows on $xy,yz,xv,zv,yt,uv,vw,wt,tu$.
* `empty` deletes only $xv$, fixes $x,z$ in the specified order and
  sets $Y=T=\varnothing$. `five` makes the same deletion, fixes the same
  anchors and frees all five remaining rows.
* `type1` through `type9` each free all rows on a distinct representative
  from [06 §1](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md).
  The verifier independently adds vertices in label order, rejecting
  a new triangle or independent four exactly when the earlier neighbours
  contain an edge or the earlier nonneighbours contain an independent
  triple. It checks independence three, removes permutation orbits in
  order of edge count then edge list, and obtains 13,842 labelled graphs
  in nine classes. The independent-mask counts are 33, 30, 29, 28, 27,
  27, 25, 25 and 23. They are 27 for the direct graph and 29 after the
  deletion.
* `whole` seeks a single independent neighbourhood on **all** terminal
  labels, hitting every old independent $C$-set of $H$. This is exact
  because only sets using the added vertex can grow. The old side
  stays induced. The test is vacuous when there are no such sets.
* `ind` and `bip` seek one or two independent rows outside the original
  shore meeting all tops jointly. Two rows are equivalent to a bipartite
  support, since a shared point is isolated in the union.
* `--legacy` additionally tests the direct graph with original anchors
  and with each single original incidence erased exactly, the other
  five rows free. Swapping $x,z$ preserves these nine edges. The
  symmetry is never used after deleting $xv$.

### Exact search and proof replay

[host.py](host.py) adapts the pinned 09 validator. It computes common
neighbours on the full graph. Nonempty common neighbourhood marks an
edge, and an edge within that neighbourhood is equivalent to a K₄.
It checks the exact terminal sign domain, split triangles, root and
alternating link, then constructs the two sides separately. For the
ambient cap, branch on inclusion or exclusion of a label. Inclusion
makes the other two points of every incident triangle a forbidden
pair. Initially the forbidden pairs are bare edges. A matching of
current conflicts costs at least one omitted point per edge. This is
a sound pruning bound for an exhaustive search for size $C+1$.

[search.py](search.py) enumerates ranks using the 09 binary recursion.
Bits indexed by traces record hits of each label. For each independent
site mask, combine the selected rows' hits at the required rank.
A remaining trace with zero available hits closes a branch. Otherwise
pick an available membership in an unmet demand, branch on it being
present or absent, and propagate row edges and site-edge conflicts.
The heuristic examines all missed tops and a first missed trace per
other mask to choose a short demand. It accepts only when no unmet
trace remains. The finite tree is exhaustive without a budget.

[verify.py](verify.py) imports no search code. It shares the host
validator, recomputes the sides, uses a different rank enumeration
(`safe_sets` with empty triangle list), generates the catalogue, and
builds masks from combinations. It reconstructs the required keys,
checks rows, fixed memberships and disjointness, and checks every hit
directly. At a negative split it verifies both branches on a still
legal membership. A leaf must name an actual independent site set and
an independent trace of exactly the required size. For every relevant
row it checks absence of existing hits and of any legal further hit.
Thus branch closure needs no verdict from the generator or a solver.

[check.py](check.py) also cross-checks the safe-set enumeration on
all 1,024 labelled graphs on five vertices. A nonterminal triangle
test marks edge 6–7 through label 8 alone, then removes its sign or
an edge supporting its marking and expects rejection. The seed test
replaces a refutation by a true near without any preceding splits.
The checker rejects the still-available hits. Removing the sole
$t$ contact of the positive table witness is rejected as well.

## Finite evidence

The reproducible domain is a **sample** of five specified inputs.
All five pass structural and full cap validation. Four pass the outside
premises. All five were solved in all requested modes. There were
**462 decisions, 424 yes, 38 no, zero unknown**, including the two
legacy suites. No classification of unsampled hosts is intended.
[Checks.txt](Checks.txt) gives exact counts on each sign and shore,
including near misses on the two missing cross pairs (`mixed`).

| Fixture | $N$ | $C$ | Outside premises | Empty edit | Five free | All yes/no/unknown |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| [edge](inputs/edge.json) | 62 | 23 | yes | 8/8 | 8/8 | 138/4/0 |
| [cycle5](inputs/cycle5.json) | 85 | 28 | fails bipartiteness four times | 8/8 | 8/8 | 162/20/0 |
| [overlap](inputs/overlap.json) | 73 | 23 | yes | 8/8 | 8/8 | 42/4/0 |
| [pair](inputs/pair.json) | 160 | 50 | yes | 7/8 | 8/8 | 41/5/0 |
| [pair2](pairs.py) with $q=2$ | 164 | 52 | yes | 7/8 | 8/8 | 41/5/0 |

| Mode | Inputs tested / accepted | All yes / no | Accepted yes / no |
| --- | ---: | ---: | ---: |
| Independent outside | 5 / 4 | 0 / 20 | 0 / 16 |
| Bipartite outside | 5 / 4 | 16 / 4 | 16 / 0 |
| Free direct | 5 / 4 | 10 / 0 | 8 / 0 |
| Empty edit | 5 / 4 | 38 / 2 | 30 / 2 |
| Five free | 5 / 4 | 40 / 0 | 32 / 0 |
| Each type 1–9 separately | 5 / 4 | 10 / 0 | 8 / 0 |
| Whole side | 5 / 4 | 10 / 0 | 8 / 0 |
| Legacy keep | 2 / 1 | 4 / 4 | 4 / 0 |
| Legacy one erasure | 2 / 1 | 216 / 8 | 92 / 0 |

There are no unknowns in any line. The order-62 control is 09's
`compact()`. The order-85 control uses 09's
`slots.build(5, [(0,2),(0,3),(1,3),(1,4),(2,4)])`. Replaying
the latter gives four negative keep tests and exactly 124 successes
among 132 erasures. The control lies outside the positive premises.
The overlap input replaces edges 19–59 and 30–44 in the order-62
input by 3–30 and 5–59 and adds the indicated neighbours at 62–72.
After recomputing all markings, both signs have $E=\{62\}$ and the
two same-shore intersections are $\{30\},\{59\}$. On sign 0 each
missing cross pair has two avoiding nears. All seven-site and whole
tests still pass.

## Input, certificates and commands

Run from this directory with standard-library Python 3.10+.
The recorded run used Python 3.12.16. Replay needs no checkout of
09 and no build. [regenerate.sh](regenerate.sh) also regenerates
every proof into a temporary directory and compares it byte for byte.

~~~sh
set -eu
tmp=$(mktemp -d)
python3 -B check.py > "$tmp/replay"
diff -u Checks.txt "$tmp/replay"
sh regenerate.sh

# One input, separately
python3 -B search.py inputs/pair.json > "$tmp/cert"
python3 -B verify.py inputs/pair.json "$tmp/cert"

# Another family member
python3 -B pairs.py 2 > "$tmp/input"
python3 -B verify.py "$tmp/input" proofs/pair2.json
~~~

For the two 09 controls give `--legacy` to **both** search and verification
to reproduce the supplied keys. Search is exponential in general.
`--nodes k` sets a per-test branching budget, zero for unlimited.
A budget or recursion cutoff in the decision tree gives `{"unknown":true}`.
An interrupted run or resource failure provides no conclusion for
unfinished cases. Replaying an unknown counts it as `?`.

The input is a JSON object with exactly these fields.

| Field | Meaning |
| --- | --- |
| `n`, `cap`, `root` | Ambient order, upper safe cap and root label, integers |
| `terminal` | Distinct labels kept from 0 through $n-1$ |
| `edges` | All unordered ambient edges as two-element arrays |
| `sign` | Triples of endpoints and 0 or 1 for exactly the terminal marked edges |

The [proofs](proofs/) dictionaries use `sign/mode` for direct, whole
and the nine types. Keys `sign/shore/mode` identify outside and legacy
tests, with `x-i` or `z-i` for deleting label $i$. Edit keys use
`sign/shore/order/empty` or `sign/shore/order/five`. Shore 0 contains
the smallest link label. Order 0 uses increasing labels at $x,z$,
order 1 decreasing. These conventions survive overlaps.

A positive value has field `rows`, an array of integer masks with bit
$i$ denoting original label $i$. Use arbitrary-precision integers.
Seven rows are in order $x,y,z,u,v,w,t$, or sites 0–6 for the catalogue.
Outside and whole tests use just their one or two rows.
A negative value has field `no` containing a tree.
A node `[row,label,yes,no]` splits the indicated membership, with
zero-based row indices. A leaf `[siteMask,traceMask]` specifies the
impossible hit. For outside and whole tests the first mask selects
all their rows and the rank is $C-1$ and $C$ respectively.

## Provenance and status

The refreshed source `research/rr-12-synthesis` was
`c2abbfcc9dec9371162213c0e5f47e5d15284953`, identical to the reference.
The target `research/rr-21-search` was absent. Git transport failed
TLS validation. The isolated sparse copy used the GitHub connector,
with the target based on the source commit. The pinned inputs below
were read separately and checked against the synthesis
[blob ledger](../12-synthesis/Sources.json).

| Report | Commit |
| --- | --- |
| 09-search | `7bca6a1eb35ead938605ba9eef7597aac4001dd2` |
| 05-free | `d94f64daa44176a1e20a841d37a1109aca40dbdd` |
| 06-topology | `a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b` |
| 07-blocked | `e077088376417b29c0a609f8863c92d523abf7b3` |

The seed and finite table are checked by exhaustive Python computations.
The family argument is a paper reduction to that seed. There is no new
Lean formalisation or change to any numerical result, shared file or
existing certificate.
