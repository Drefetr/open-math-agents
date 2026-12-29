# Round 3 · 34 · Referee report

**The common induced gain in Matching is exactly $C-2$.** This holds on
every sufficiently large instance constructed there, with the added
vertices independent and the same new edges on both sides. If their
contacts are confined to the exterior the answer is $C-3$. On just one
side, allowing the contacts to depend on the sign, it is $C$.

All four main arguments in [24](../24-synthesis/README.md) pass.
The notes below supply the dependencies, detailed counts, proof
qualifications and stronger statements. No change to a source proof
is needed.

| Argument | Conclusion under the stated hypotheses | Proof and ledger |
|---|---|---|
| Matching | On each of eight orders of one signing the $T$-empty obstruction has a unique minimal list of $2^k$ original demands, $k/C\to0.3745$. One actual bare contact pays it | [MatchingAudit.md](MatchingAudit.md) and the exact gain proof below |
| Debt | The minimum over arbitrary legal cross edges is correct for fixed projected rows. Allowing several free pairs at each restoration gives the exact joint Hall condition in (3) there | [DebtAudit.md](DebtAudit.md) |
| Free | Under independent outside blockage on both shores of one sign, a bipartite outside hit on just **one** suffices when the exterior or its restriction to the union of lowers is disconnected | [Rows.md §§1–2](Rows.md) |
| Sides | An independent two-point mixed-near transversal suffices if both endpoints of **one retained matching edge** cover all edges in the union of the two open neighbourhoods in $M$. Only the class 6 branch guarantees the entire exterior in this proof | [Rows.md §§3–4](Rows.md) |

## 1. Exact simultaneous gain

Use the host, terminal set and particular signing in Matching §1, with
the four separation tests, added degree $O(h^3)$ and the eight reserved
points. Let $H_s$ denote the whole old side for sign $s$. A gain of $t$
means adjoining $t$ **mutually independent** vertices, with $H_s$ induced,
giving a triangle-free graph of independence number at most $C$. For
a common gain the rows on the old labels are identical in both graphs.
No old edge may change. There is no assertion that the two enlarged
graphs are the sides of a new signed host.

Write $o,p$ for the root pair, $i$ for a link and $\bar i$ for its
shore mate. Use the notation and the proved estimates of
[MatchingAudit §§1–3](MatchingAudit.md). In particular $P$ is the
exterior, $n=h^{20}$, $b=2n+33$ and $C=b+1$.

### Upper bounds

For exterior contacts alone, all new vertices can join $p$ and a
whole shore. This gives $t\le C-3$ even for a single sign.

For a common extension, **no new row can contain a link $i$**. Suppose
a row does. Triangle-freeness on both sides excludes the root from the
row by the sign retaining $oi$. Now take the sign $s$ omitting $oi$.
It also omits $o\bar i$. The row misses $L_i^s$ and takes at most one
endpoint per edge of $H_i^s\cup B_i$ (here $H_i^s$ denotes the private
pairs). Choose a missed endpoint per pair. These choices and $L_i^s$
give a near missing the new row and the row of $\bar i$. This near
with $o,\bar i$ is an independent old $C$-set. To prevent its extension
the new row must contain $\bar i$ too.

Now the row misses both link rows of this shore on $s$. The two
planted tops of the shore with the root are independent old $C$-sets.
Their only possible hits are respectively $q_0,q_1$. These endpoints
are adjacent, a contradiction. The argument compared root incidences
between signs only. Every trace was used on its own sign.
Consequently an entire shore can join all the new vertices and
$t\le C-2$. The trivial bound on one sign with arbitrary contacts is
$t\le C$.

### A supply of independent rows

For $t_0=2n+O(1)$ ordinary new vertices there are rows in $P$,
independent even in the ambient exterior, with the following properties.
Write $a=\lfloor n/1000\rfloor$. Neighbours here refer only to the new
incidences between these vertices and $P$.

1. Every $1\le d\le a$ ordinary vertices together see at least $32d$
   distinct labels of **each** $F_i$.
2. Every $1\le u\le a$ exterior vertices together see at least $4u$
   distinct ordinary vertices.
3. Between any $a$ ordinary vertices and any $a$ exterior labels
   there is at least one incidence.

Indeed independently sample each incidence with probability
$\rho=h^{-19}$. Exclude any $32d$ points of the target pool in test 1
or any $4u$ vertices on the other side in test 2. The remaining means
are $\Omega(dh)$ and $\Omega(uh)$. The number of choices for source
size $v$ is $\exp(O(v\log h))$. In test 3 the mean is $\Omega(nh)$
against $\exp(O(n))$ choices. Thus simultaneously at least half the
means remain with high probability, by the binomial lower tail.

The ambient exterior has order $O(n)$ and maximum degree
$\Delta=O(h^3)$. In one row the probability of containing two distinct
old edges is at most
$$
 O\big((n\Delta)^2\rho^4+n\Delta^2\rho^3\big)
       =O(h^{-30}+h^{-31})
$$
by separating disjoint edges from wedges. For one exterior vertex, the
probability of being an endpoint of such a conflict (an old edge within
a row) in two different rows is at most
$O(n^2\Delta^2\rho^4)=O(h^{-30})$. Both bounds survive union over
$O(h^{20})$ choices. Erase both incidences of every conflicting edge.
At most two per row and one per exterior vertex disappear, so each
of the preceding lower bounds still gives a positive count outside
every excluded set. This proves 1–3. The rows can overlap across
different new vertices.

### Attainment with common rows

Use $C-3$ ordinary vertices for the exterior-only problem. For the
common problem use $C-2$ ordinary vertices, add $o$ to the first row
and $p$ to the second, excluding the four exterior contacts of $p$
from that row. The latter exclusion can be imposed **at sampling**,
losing at most four candidates overall. The estimates still hold and
every row is independent on both signs. These are all the new edges.

Fix a sign. Consider an independent set with $\ell\ge1$ new vertices,
exterior part $I$, and at most three old boundary vertices by the
perfect matching. With $I$ empty the exterior-only count is immediate.
In the common problem any boundary triple takes $o$ or $p$, excluding
at least one new vertex. For $1\le |I|\le a$, property 2 excludes
at least $4|I|\ge |I|+3$ new vertices. For $|I|>a$ property 3 forces
$\ell<a$. If $|I|\le b-.01n$ there is ample room. Otherwise the two
complete cases of MatchingAudit §2 apply. In the top case the loss
from the two dominant pools is at least $\max(10j,4\ell)$, where $j$
counts outsiders. Hence $|I|\le b-3\ell$. In the link case the loss
of at least $4\ell$ from its one pool is unspent and
$|I|\le b-1-4\ell$. Either way $|I|+3+\ell\le C$.
This proves both simultaneous optima.

### Attainment on a fixed sign

On sign $s$ use $C-6$ ordinary vertices with properties 1–3. Add
six more independent vertices, one for each old boundary vertex.
The two for $o,p$ take their respective boundary point and eight points
of every pool. For a link $i$, denote its opposite matched partner by
$c'$ and the other opposite link by $c$. Its special row takes

* $i$, and also $o$ if $oi$ is absent on this sign,
* the endpoint of $B_i$ attached to $c$,
* eight points of every pool except $F_i$.

These boundary and $B_i$ contacts are independent. Choose the finitely
many special pool contacts distinct across special rows, avoiding
neighbours of earlier choices in that row, possible by the degree bound.
No pool point touches $o,p$ and only $F_i$ touches $i$. Overlap
with ordinary rows does not matter.

An empty exterior part allows at most $C$ vertices since each selected
old boundary point costs its own special row. The small nonempty $I$
argument is unchanged. For $|I|>a$ at most $a-1$ ordinary vertices
can be selected, so again only $|I|>b-.01n$ needs consideration.
Let $d$ of the $\ell$ selected new vertices be ordinary. If $d\ge1$
then $32d\ge4\ell$ since $\ell\le d+6$. If only special vertices
are taken and $\ell\ge2$, each pool loses at least $8(\ell-1)\ge4\ell$.
This recovers the preceding estimates. One special vertex for $o$ or
$p$ works the same way.

It remains to rule out a missed old $C$-set for a single special
vertex at $i$. Such a set requires $|I|\ge b-2$, so the pool hits
force the link case at $i$. By MatchingAudit §3 the private sign is
$s$, there are no outsiders or opposite contacts, and the selection
is full or one short on $L_i^s$ and the matching (one place per edge).
The link $c$ is unavailable even at loss one. In fact $L_i^s$ contains
at least two contacts of $c$, one small-column point of state $s$ in
each shore's core, since the link edge $ic$ has colour $1-s$.
Also $i$ is excluded by the special row. The root and $\bar i$ cannot
both occur, since either their edge remains or the row takes the root.

* At full size $b-1$, $p$ is excluded by the distinguished point and
  $c'$ by the forced endpoint of $B_i$ (the endpoint at $c$ is in
  the row). At most one boundary vertex remains.
* At $b-2$ a boundary triple is needed among $o,p,\bar i,c'$.
  Since $op$ is an edge and $o,\bar i$ cannot coexist, the only
  possibility is $p,\bar i,c'$. This costs both the distinguished
  point and the $B_i$ place, exceeding the one available loss.

This proves the single-sign optimum. It uses different special rows
on the two signs, explaining exactly where the common upper bound
ceases to apply.

## 2. What remains open

For the universal five-row question the first missing implication is
still simultaneous completion after deleting $xv$. On a fixed order
and after passing every mask avoiding $v$, one needs an independent
$V$ off $A'\cup U\cup W$ hitting every top missing $Y$ or missing
$T$, and every near missing $A\cup T$. The new pair $xv$ is
paid by $A$. The four guaranteed preliminary orders of 16 Pivot do
not provide this $V$. Neither the large extensions above nor the
two-link criterion prove that some order works on every input.

The examples use one signing. The Matching example has no active debt.
The Debt example treats both sides after all tie choices in its
specified adaptive walk. Its loss formula concerns prescribed rows.
There is no obstruction here to arbitrary comparisons, all signings
or all possible live routes. No statement requires saturation or
independence-criticality.

## 3. Finite controls and proof status

The four audit notes (including this file) are paper mathematics.
The finite checks below use the Python standard library. They take no
solver output or decisions as input. [Checks.txt](Checks.txt) records
the commands and output. Run from this directory with Python 3.12
(tested with 3.12.16).

~~~bash
set -euo pipefail
tmp=$(mktemp -d)
{
  for file in matching.py debt.py host.py rows.py; do
    echo "python3 -B $file"
    python3 -B "$file"
  done
} > "$tmp/replay"
diff -u Checks.txt "$tmp/replay"
python3 -B ../24-synthesis/cube.py > "$tmp/cube"
diff -u ../24-synthesis/Checks.txt "$tmp/cube"
~~~

* [matching.py](matching.py) rebuilds the **prescribed** graph with
  $n=1200,f=490,d=54$ chosen to fit the helpers. It checks all edge
  markings, split triangles, K₄ exclusion, all high core candidates,
  private matching supports, wrong-sign guard squares, the eight
  conditional single-sign link cases and the masks for each deletion.
  The 17,960-vertex control has no sampled separation edges. The
  asymptotic existence and whole cap use the paper proof.
* [debt.py](debt.py) checks all 512 spoke words, printing a witness
  for each single violation. The two pentagons in 19 §4 give the
  short unsatisfiability certificate. Starting with the shared spoke
  equal to the first edge of either pentagon forces alternating
  colours along four edges and a violation at the last edge. The
  first edges have opposite colours. The script verifies the full
  truth table independently of this propagation.
* The same script generates the whole site graph and enumerates its
  independent selections. For **each** allowed set $U$ of blocks
  permitted to use $u$ or $w$, the maximum of site count minus $r$
  and the minimum local charges of 20 §3 is checked against
  $\alpha(\Gamma[U])$, computed independently from the block edges.
  This tests all monotone union penalties at once. For a selected
  support $U$, a largest independent subset of $U$ earns at least
  its score and costs no more in labels. Conversely each independent
  $U$ attains its size with support contained in $U$. The tests cover
  every mixture of internal graphs, derangement and oriented simple
  graph at two and three blocks, plus one mixed pattern on each of
  nine derangements at four blocks. There are 7,021,580 independent
  selections and a separate 38,416 comparisons with explicit distinct
  representative tests on three labels.
* [host.py](host.py) builds actual finite K₄-free graphs with signed
  remainders for the Debt construction, **omitting the senders**.
  Each substitute seed has the two pentagons, apex, centres and
  private blockers of 19 before forcing. The deleted vertices are
  prescribed. These tests establish no live choice or noncolourability.
  For the specific rows in the examples, the script checks marking,
  all triangles, both sides, private and free contacts, the planted
  sets, bare and clause rows and the allowed cross pairs on the
  lower witnesses. Label sets are bit masks starting at bit zero.
  For two blocks the oriented complete graph has greatest witnessed
  loss one with menu 1 and zero with menu 3. The **upper** bound and
  exclusion of every legal way to spoil the witnesses are proved in
  DebtAudit. Its live version uses the sender input of 19.
* [rows.py](rows.py) constructs output graphs and directly checks
  their independence numbers on abstract data, including 1,500
  shared-neighbour cases and 13,908 ordered inputs for Sides. See
  Rows §4 for the explicit six-point witness and domain.
* The original cube transcript also matches. The controls above
  import no synthesis code. No negative conclusion depends on failure
  to find a solution. The complementary endpoints in MatchingAudit
  and the explicit independent sets for each $A,X$ in DebtAudit are
  uniform certificates on the stated families.

**Lean.** The payment definitions and stopping rules were read at the
base. No Lean build was run for this audit. The earlier replay reported
by 24 for 23 concerns the finite row criteria. It does not certify
these four paper arguments or the new strengthenings.

## 4. Source record

The refreshed source [research/rr-24-synthesis](https://github.com/Drefetr/open-math-agents/commit/11e151991283a453d6fa95bc38288f297f328b7a)
was exactly **11e151991283a453d6fa95bc38288f297f328b7a**, unchanged
from the reference. The assigned branch was absent at initial inspection.
Git transport failed TLS verification. The GitHub connector supplied
an isolated sparse checkout of the reading files with blob hashes
verified locally. Earlier reports were read separately by commit and
checked against [Sources.json](../24-synthesis/Sources.json).
The source and the temporary snapshot of pinned reports were kept
separate. The publication uses the complete upstream tree at that
commit as its base in the fork, with additions only in
RamseyRelative/Parallel/34-referee/ on research/rr-34-referee.

| Earlier reading | Full commit |
|---|---|
| 14 §§3–4 and Contacts | 6bd3994f5518cca5f34205db44e5f6a140adb749 |
| 16 Separation, Pivot and Contacts | e1f3fba8e3c91aa84a618134f9ce1eb226429aa3 |
| 17 §§2–3 | e018e9ce30eaae382636da1aa6ee270a8fc7ea22 |
| 18 §1 | b2ed23ecf1c17f363a1ac2102491b85476630755 |
| 19 §§1–2 and 4–7 | 2564b22e1ba4a211bc38826645fd543697115336 |
| 20 §§1–3 and Examples §§1–4 | ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb |
| 21 individual requirements | 50414e359ec3c5f801335f228e443a14757b42da |

For the scope comparisons in Free §3 see also 13 and 15 at the same
manifest. The common definitions come from [Split](../../Alternating/Split.md)
and [Seven §1](../../Private/Seven.md).
