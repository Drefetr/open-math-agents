# Repeated-anchor packing can fail on all eight orders

**Theorem.** For arbitrarily large safe caps there is a finite K₄-free
host with every label terminal, one good signing and an alternating root
as in [Split](../../Alternating/Split.md), with the following properties.

* On each sign and off either shore, there is a **unique inclusion-minimal**
  bipartite transversal of the tops. It is a path on 60 vertices.
  No independent transversal exists there.
* On each of the eight ordered choices, for **every** admissible pair
  $Y,V$, even **one** independent row off the repeated anchor cannot hit
  all nears missed by $Y\cup V$. Thus both the repeated and unequal
  exclusions of [17 §1](https://github.com/Drefetr/open-math-agents/blob/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology/README.md)
  fail, allowing the third row in the unequal version to vary freely.
* Class 7 on the same order succeeds after
  **one contact erasure** at site 3, the unrepeated anchor. If the union
  of the first three rows must still contain the entire old shore, the
  minimum is **two erased incidences**, one at each repeated copy.
  Alternatively deleting just $3u$ works with all three anchors unchanged.
* Class 6 works with the four original link rows and the actual row of $p$.
  All nine unrestricted independence-three types work on either sign.

The obstruction is at the near rank. Singleton top projections force
the entire path into the outside support. Each endpoint of a planted
matching would form an odd cycle with this path. A near set can
therefore take the whole repeated anchor and one endpoint of each
edge, choosing every endpoint to avoid any proposed last row.

Every demand has at least two available labels under the four
independent blockages (§1). In this family the obstructing demands have **linearly many** available labels.
The 32 successes in [Cross.txt](../24-synthesis/Cross.txt) therefore do
not extend to a theorem. No saturation or criticality is assumed. The
construction is far from saturation.

This is a paper proof with a deterministic specification of the hosts.
[Construction.md](Construction.md) proves the host facts, including
the full ambient safe cap. The local controls below are separate.
No claim is made about all signings of these graphs, all live routes
or a walk with outstanding debt. There is no new Lean result.

## 1. Exact packing and its reversal

Take a finite K₄-free host of safe cap $C\ge4$. A safe set contains
no triangle and no bare edge. Mark edges lying in triangles before
any deletion. Fix one signing on the terminal labels splitting every
remaining triangle. Both sides retain all bare edges and their own
sign, so each is triangle-free and its independent sets are safe.
Delete the alternating root with its unique bare neighbour $p$ and
four marked neighbours inducing the alternating square to obtain
the exterior $P$. On one side write $J=H[P]$,
$b=C-1$, $m=b-2$. The independent traces of ranks $b,b-1$ are
the tops and nears. The root gives $\alpha(J)\le b$. The original
rows $A,A'$ and $D,D'$ individually hit the tops and each shore
jointly hits the nears, by inserting the root with a missed vertex
or shore safely. Write $E$ for the exterior row of $p$.
The retained matching is $AD',A'D$. Write
$Z=P-(A\cup A')$.

In order $1,2,3,u,v,r_0,s_0$ take the complete bipartite graph between
$123$ and $uv$, plus $1r_0,2s_0,r_0s_0$. With rows
$(A,A,A',Y,V,R,S_0)$ the triangle conditions say that each row is
independent, $Y,V\subseteq Z$, $R,S_0\subseteq P-A$ and
$R\cap S_0=\varnothing$. Neither last site sees 3. **Both may use
$A'-A$.** No restriction excludes their intersection with $Y$ or $V$.

The independent triples are $123,23r_0,13s_0,uvr_0,uvs_0$ and there
is no independent four. The first three triples contain a shore.
The pairs without an anchor are $uv,ur_0,vr_0,us_0,vs_0$. By the exact
completion maximum
$$
 |I|+\alpha\left(J\left[P-\bigcup_{i\in I}R_i\right]\right)
$$
for independent site sets $I$, it remains exactly to hit all tops by
$B=Y\cup V$ and to hit each member of
$$
 \mathcal F=\{T\text{ top}:T\cap Y=\varnothing\ \text{or}\ T\cap V=\varnothing\}
 \ \cup\ \{U\text{ near}: U\cap B=\varnothing\}
$$
by **each** of $R,S_0$. This is the criterion of
[06 §3](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md).
It uses only graph independence after editing.

**Reverse test.** Fix disjoint independent $R,S_0$ off $A$. Call a
trace deficient if it misses at least one of these rows. Choose a
bipartite $B\subseteq Z$ meeting all tops and all deficient nears.
Duplicate each isolate of $J[B]$ in both $Y,V$, which can only help.
Choose a reference bipartition on each remaining component $K$. Its
two colours can only be flipped together. For each deficient top
without a duplicated point require the values
$$
        c(x)\oplus f_{K(x)},\qquad x\in T\cap B
$$
to include both bits, where $c$ is the reference colouring and there
is one variable $f_K$ per component. This is necessary and sufficient.
Indeed a shared point must be isolated, and any successful colouring of
a nontrivial component is one of its two flips. A deficient top with
both reference colours in one component passes automatically. Otherwise
its clause requires the indicated literals to be nonconstant. Testing
all flip vectors is an exact constructive procedure for each support.
In particular the union test alone does not imply these clauses.

**Small projections.** Every ambient neighbourhood is safe. Its
internal edges are marked through the centre and it is triangle-free
by K₄-freeness. Thus a link vertex $a$ has at most $C-3=b-2$ exterior
neighbours, after counting the root and the two opposite link vertices.
On the *other* sign its signed row is an independent top transversal.
It must meet the other shore's signed union there by independent
blockage. This common contact makes a triangle with two links, so its
spoke from $a$ is marked and absent on the current sign. Consequently
$|A|\le b-3$ on **every** order. Tops have at least three and nears
at least two labels off $A$. Only incidences were compared across signs.

If $|A|=b-3$, put $U=P-(A\cup N_J(A)\cup B)$. The two-label projections
are exactly the nonedges of $J[U]$, by adjoining $A$. Every endpoint
of a nonedge is forced into $R\cup S_0$. Any two forced points require
opposite colours, by independence for edges and the two-hit test for
nonedges. Hence these demands alone are solvable iff at most two
vertices are incident to nonedges, equivalently at most one nonedge.
Three forced points yield a contradiction even when some of their
pair constraints come from $J$. If $|A|<b-3$ there are no such demands.

## 2. An obstruction that survives every support

Here is a certificate on one ordered shore. It can be checked without
enumerating supports or flips.

1. A bipartite $Q\subseteq Z$ hits all tops. For each $q\in Q$ a top
   projects onto exactly $\{q\}$ in $Z$.
2. There is a matching of $k$ pairs in $Z-Q$, inducing just those edges,
   with no edges to $A$ in $J$. We have $|A|+k=b-1$.
3. Every endpoint sees the ends of an odd path in $J[Q]$.

Every eligible $B$ contains $Q$. An endpoint in $B$ would make an odd
cycle, even if shared isolates are allowed. Thus for every choice
$\epsilon$ of one endpoint per pair,
$$
             I_\epsilon=A\cup\{\text{chosen endpoints}\}
$$
is an independent near missing $B$. Given any proposed independent $R$
off $A$, choose on each edge a point outside $R$. This exhibits an
actual missed near. The same argument defeats the unequal exclusions,
since $uvr_0$ still requires an $R$ off $A$ and $uv$ still requires an
outside top hit. It does not matter what the third row is.

The [construction](Construction.md) realizes this simultaneously with
one common $Q$ and eight separately justified matching lists. It combines
the singleton projections of [Bipartite/Example](../../Bipartite/Example.md)
with the protected matchings of
[16, Separation](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md).
New edges into the forced path are essential. In [24's matching family](../24-synthesis/Matching.md)
there is no such restriction keeping the endpoints out of the support.

**Quantitative form.** Identify the $2^k$ nears with binary strings.
For two disjoint independent final rows there is a complementary pair
of strings missed by the first and second row respectively. On each
edge choose a bit missed by the first whose opposite is missed by the
second. This is possible even if one or both rows skip the edge.
Conversely, to miss exactly these two demands on this list, put the
complementary choices in the two rows. Therefore a sublist, testing
both rows on every listed near, is infeasible exactly when it meets
every antipodal pair. The minimum size is $2^{k-1}$. If demands count
individual site masks, the corresponding minimum is $2^k$, one from
each pair $(uvr_0,I_\epsilon),(uvs_0,I_{\bar\epsilon})$.
The minimum in each convention counts only this matching list,
with the outside top test imposed.
In §3 we show that other requirements need not interfere with the
complementary choices. There is a short structural proof despite the
large number of trace tests.

## 3. What first succeeds

Use the notation and rank conclusions proved in [Construction.md §§1–5](Construction.md).
For repeated link $i$ let $j$ be its mate. Every top contains both
whole $F$ pools of some shore and meets $Q$. Every near is of one
of two kinds.

* In the shore case it contains all but at most one point of the two
  pools together and no points of the other two pools.
* In the link case at $\ell$ it contains all of $F_\ell$, no other
  pool, and an endpoint of the special pair $W_\ell$. On the chosen
  sign it is exactly one of the matching nears at $\ell$.

Call a row choosing two points in each of a specified list of pools
a pool row. Use fresh points in the cell $(0,0)$ each time. All $F$
points in that cell are jointly independent and avoid $Q$ and the
special pairs by construction. A pool row omitting just $F_i$ hits
all tops and all nears except possibly the link case at $i$. It is
disjoint from $A$. For §2's complementary choices, use two such rows
with the four reserved points per pool and add the matching choices
to them. The reserves miss every matching endpoint. With $Y,V$ the
two path colours, the only misses are the specified two mask and trace pairs. This
also explains why the certificate is sensitive to testing the two
rows separately.

**One incidence, same topology.** Keep sites 1 and 2 equal to $A$.
From site 3 erase just $g\in F_j$ in the special cell. An original
top or near containing $g$ still sees that row, since it contains
another $F_j$ point. All other old hits survive. Put $W_i=\{z_0,z_1\}$
and choose $h$ in one opposite pool in that cell. Take
$$
     Y=\{g,h,z_0\},\qquad V=\{z_1\},
$$
and two disjoint pool rows omitting just $F_i$ for $R,S_0$. The
triangle conditions hold. Every top uses $g$ or $h$. Nears at $i$
use $W_i$, and all remaining nears meet both final rows. The original
mask proof applies to the trimmed third row by the rechecked hits.
The extra freedom here is precisely that $g$ is now available to
$Y$ even though $g\notin Z$. Zero erasures remain impossible even
with additions, by §2.

**Preserving the union.** If the first three rows still cover the
original shore, $B$ stays outside it. One erasure leaves at least one
of sites 1 and 2 containing all of $A$, so the argument at its
adjacent last site still applies. Conversely erase distinct
$f_1,f_2\in F_i$ in the special cell from sites 1 and 2 respectively.
Keep 3 unchanged and take the two path colours. Use the preceding
pool rows, adding $f_1$ to $R$ and $f_2$ to $S_0$. These now hit all
tops and nears, and the same recheck as for $g$ preserves all anchor
hits. Each removed contact is retained at the other copy.

**One site-edge deletion.** Delete $3u$, retaining $A,A,A'$.
This is class 4 in order $(v,1,2,3,u,r_0,s_0)$. Choose two plain
pairs $x_1z_1,x_2z_2$ in the special cell of the matching at $i$ on
this sign. Take $V=\varnothing$. Use three pool rows omitting $F_i$
for $Y,R,S_0$, using the same cell, and add $x_1,x_2$ to $Y$, $z_1$
to $R$, $z_2$ to $S_0$. These are legal since $3u$ is gone. Every
independent pair has a top transversal since only $V$ lacks one.
The new triples are $3ur_0,3us_0$ and there is no four. Every near missing $Y$ must be at
$i$ and then contains both $z_1,z_2$, paying these and $uvr_0,uvs_0$.
The other triples contain a shore.

**Class 6 with original contacts.** In catalogue order take edges
$01,02,03,14,25,36,45,46$ and rows
$(Y,E,A,A',V,D',D)$, using the two path colours. They avoid all link
rows and $E$, and matched rows are disjoint. Pair $04$ uses the path.
Any other independent pair contains a link row. Triples
$056,123,156,234$ contain a shore. For $126,135$ a near missing the
two indicated link rows must meet $E$ by the original cap, since
otherwise it takes $p$ and both links in that side.

**All nine with free rows.** Give each site a disjoint pool row
using all four pools. Every row meets every top and near. This works
for any triangle-free site graph of independence three, without
exhaustive search. Each successful graph here has order $|P|+7=N+1$
and keeps $J$ induced. None of these arguments transfers traces
between signs or requires safety after rewiring.

The first general implication left open here is whether *some*
independence-three topology with unrestricted rows must work on
some sign under the four outside hypotheses and blockages. Even
universal sufficiency of a one-contact erasure for this prescription
does not follow from the family.

## 4. Provenance and controls

Refreshed `research/rr-24-synthesis` at
`11e151991283a453d6fa95bc38288f297f328b7a`, identical to the reference.
The target `research/rr-29-packing` was absent. After Git transport
failed TLS validation, an isolated sparse copy was obtained through
GitHub. The earlier inputs above and
[21's search and verifier](https://github.com/Drefetr/open-math-agents/tree/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search)
were read at the commits in the two synthesis ledgers, with Git blob
checks. No change to those inputs, other branches or shared results.

**Reproduction.** From this directory, use standard-library Python
with assertions enabled (tested with 3.12.16).

```bash
set -eu
tmp=$(mktemp -d)
python3 -B check.py > "$tmp/results"
python3 -B controls.py >> "$tmp/results"
diff -u Checks.txt "$tmp/results"
```

[Checks.txt](Checks.txt) records the output. [cell.py](cell.py) generates
the two types of prescribed cell, with 917,568 and 924,676 positions.
The shared six boundary and 60 path labels are included in each local
graph for checking incidences. The two local edge counts therefore
cannot simply be summed. [check.py](check.py) recomputes marking,
triangle splits and K₄ exclusion from adjacency. It tests the core
losses at 32 and 31, the 240 singleton projections in the special
cell, the contributions to the signed matching witnesses in both cell
types and the odd cycles excluding every endpoint. It reconstructs
guard and penalty payments from edges, and checks the displayed
repair rows locally. This is a direct check of witnesses with no
solver decisions.

[controls.py](controls.py) checks the coordinate graph over the smaller
field of order 32, the scalar bounds at exponent 96, the complementary
misses for matchings of one to six pairs (117,649 disjoint assignments
at six), and the repair masks against the guaranteed hit patterns.
The near-pattern loop includes supersets of the cases needed by the
proof. The two cell checks and the small field test do not instantiate
a whole host. Cross-cell separation, the global cap and classification
of traces, and the negative conclusion for arbitrary supports are proved
on paper. The matching and path give a certificate for every candidate
as in §2, independent of any search.
