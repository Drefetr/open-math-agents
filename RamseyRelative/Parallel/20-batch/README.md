# Paying interacting alternating boundaries

**Two blocks.** A local seven-site repair may spend contacts on the
very boundary removed by the other repair. Section 1 gives an exact
test for one common choice of cross edges after exposure. Section 2
gives a sufficient rule using just four edges for two blocks. Section 3
allows shared resources and gives a sharp formula. All three work on
one fixed sign.

**Sharp examples.** [Examples.md](Examples.md) gives a family of signed
hosts with all four local bipartite hypotheses at every designated root,
no independent outside transversal in any orientation, and every
$p_i$ of degree two on both sides. All the following local $xv$-deleted
repairs work individually. The bounds concern fixed projected rows.

| Construction on $d\ge2$ blocks | Result, allowing arbitrary triangle-free cross edges |
|---|---|
| [Two contacts lost at each block](Examples.md#3-two-lost-contacts-and-the-minimum-number-of-cross-edges) | Exactly $2d$ cross edges needed for cap $C$. Adding one common pair of exterior vertices to the $W$ rows reduces this to $2d-3$ |
| [Shared resources](Examples.md#4-the-exact-shared-resource-formula) | Minimum independence number $C+\max_{A\text{ independent in }\Gamma} (\lvert A\rvert-\lvert\bigcup_{i\in A}L_i\rvert)$ for arbitrary block graph $\Gamma$ and nonempty label sets $L_i$ |
| [Two empty rows](Examples.md#5-keeping-both-y-and-t-empty) | $Y=T=\varnothing$ with two common resources works for every $d$. For two blocks exactly four edges are needed |

For singleton choices from menus, paying the batch in the second row
is equivalent to list-colouring the complement of $\Gamma$. The empty
graph recovers matching. A complete graph permits one label for the
entire batch. For two blocks with the **same** singleton choice the
optimum is $C+1$ or $C$ according as the one interaction is blocked
or permitted. In particular a matching of the proposed labels is not
necessary in general. None of these optima bounds an unrestricted
Ramsey comparison.

## 1. Exact cover on one sign

Use a finite K₄-free host of safe cap $C\ge4$. Marking is ambient and
unchanged by deletion. A safe set contains no bare edge and no triangle.
On the terminal set $F$ of order $N$, fix one good signing splitting
every surviving triangle and one side $H$ retaining all bare edges and
one sign of marked edges. It is triangle-free. Every $H$-independent set
is safe, since any triangle in it would have to be entirely of the
other sign.

Let $B_i$ be pairwise disjoint six-vertex boundaries for $1\le i\le r$.
Each root $o_i$ sees just $p_i$ by a bare edge and the four vertices
of its alternating marked link. Before exposure use
$P_i=F-B_i$, $J_i=H[P_i]$. With $b=C-1$, tops, nears and lower traces
mean **all** independent sets of sizes $b,b-1,C-3$ in this graph.
For a shore $A,A'$ use the original exterior rows of its vertices.
Each hits all tops and the union hits all nears by safe insertion
of the root and the missed shore vertices
([Split](../../Alternating/Split.md)). The outside test asks for a
bipartite subset of $P_i-(A\cup A')$ meeting all tops. Apply this
separately to the two shores on each sign in $F$. [Examples §2](Examples.md#2-safe-cap-and-local-outside-tests)
does so before any joint exposure. The transfer lemmas themselves
use neither this test nor its independent version, saturation,
criticality or a leaf assumption.

Now put
$$
 P^*=F-\bigcup_i B_i,\qquad J^*=H[P^*],\qquad c=C-r .
$$
All roots can join any independent trace $I$ of $J^*$, so
$\alpha(J^*)\le c$. This gives $C-2$ for two blocks. No local outside
test is assumed to survive here.

**Rows first.** Fix a triangle-free graph $Q_i$ on seven sites per
block. For each proposed local row $\rho_{is}\subseteq P_i$ record
$$
 R_{is}=\rho_{is}\cap P^*,\qquad
 D_{isj}=\rho_{is}\cap B_j\quad(j\ne i),\qquad
 F_i(I)=\{s:R_{is}\cap I=\varnothing\}.
$$
The $D_{isj}$ are discarded, even when their labels are reused.
For an old trace $I\cup\bigcup_{j\ne i}T_j$ with $T_j\subseteq B_j$,
availability had the additional tests $D_{isj}\cap T_j=\varnothing$.
Thus $F_i(I)$ includes all newly released sites. There is no
automatic edge from a site to an old name in a different block.
New rows directly on $P^*$ are allowed if the prescription permits
them. Fix all rows independently of the eventual trace. Check that
each is independent in $J^*$ and that the two rows on each internal
edge are disjoint. If a choice fails, reconsider the rows before
searching for cross edges.

**Then edges.** For two blocks the individually legal universe is
$$
 \mathcal E=\{st:s\in Q_1,\ t\in Q_2,\ R_{1s}\cap R_{2t}=\varnothing\}.
$$
Two edges conflict exactly if they share an endpoint and their other
ends are adjacent in their block. For every independent $I$ in
$J^*$ and independent $S_i\subseteq F_i(I)$ with
$|S_1|+|S_2|=C+1-|I|$, make the clause
$$
                    \mathcal E\cap(S_1\times S_2).
$$
Choose **one** conflict-free subset of $\mathcal E$ hitting every clause.
An empty clause, including a one-sided excess, is fatal. Duplicates
and supersets of another clause may be discarded.

**Proof of equivalence.** Triangles with two exterior points are
excluded by row independence. Those with one are excluded by
disjointness, and those using two blocks and no exterior points
are exactly the conflicts. This proves legality of the entire union.
A missed clause gives an independent $(C+1)$-set. Conversely any
larger violation can be shrunk to the stated equality keeping its
exterior trace, since $|I|\le C$. Equivalently, one can skip enumerating
$I$ and generate inclusion-minimal offending site choices by the test
$$
 |S_1|+|S_2|+
 \alpha\left(J^*\left[P^*-\bigcup_{i=1}^2\bigcup_{s\in S_i}R_{is}\right]\right)>C .
$$
Here and below the union runs over each block and its selected sites.
This is the fixed-tail calculation of [Joint §§1–2](../../Traces/Joint.md),
including traces permitted by removing old edges. [cover.py](cover.py)
implements the trace version and branches on a shortest unhit clause.
Every feasible completion contains some edge of that clause.

**Why individual clauses do not suffice.** As an abstract input, take
$C=4$, exterior $K_{2,2}$ with parts $pq,mn$, left nonedge $ab$
and right edge $cd$. The rows in order are $\varnothing,\{p,q\},\{p\},\{q\}$.
On trace $mn$ the triples $abc,abd$ force $ac,ad$ respectively.
Both are individually legal, but the two together make a triangle.
All other traces fit even without cross edges. This example checks
the cover logic only and makes no host claim.

For more blocks replace the rectangle by the union of all pairwise
rectangles on a violating tuple. In addition to the two-edge conflicts
forbid every chosen triangle on **three different blocks**. The same
proof works. This describes an exact finite test for arbitrary
prescribed blocks, without requiring any single local solution.
Below we construct the edges explicitly.

## 2. Two cross edges per block

Use sites $x,y,z,u,v,w,t$ with the eight edges
$$
                  xy,\ yz,\ zv,\ yt,\ uv,\ vw,\ wt,\ tu .
$$
This deletes $xv$ from [Seven §1](../../Private/Seven.md). We use
$X,Y,X',U,V,W,T$ for their rows. Use the following conditions only on
independent traces $I$ of size $>c-3r$. All smaller ones pass since
$xy,zv,wt$ are disjoint edges, giving at most four sites per block.

Suppose there are nonnegative charges $a_i(I)$ with
$\sum_i a_i(I)\le c-|I|$. Require a charge of at least one if
any of $z,v,u,w,t$ is available, and at least two if both sites
of any of $zu,zt,vt,uw$ are available. The charges may come from
joint rank inequalities. No partition is required.
Choose a fixed-point-free permutation $\pi$ with
$X_i\cap(Y_{\pi(i)}\cup W_{\pi(i)})=\varnothing$.
Add just
$$
                     x_i y_{\pi(i)},\quad x_i w_{\pi(i)} .            \tag{1}
$$

**Theorem.** These edges give order $N+r$ and independence at most
$C$, with $J^*$ induced. Indeed the cross graph is bipartite and its
only multiple neighbours in the same block are $y,w$, nonadjacent.
For each independent choice $S_i$ of available sites we have
$$
 |S_i|\le a_i(I)+[x\in S_i]+[S_i\cap\{y,w\}\ne\varnothing].           \tag{2}
$$
If $y,w$ are both taken, only $u$ can join them. Use the charge
for $w$ or $uw$. Otherwise the uncounted sites lie on the path
$z,v,u,t$ whose independent pairs are $zu,zt,vt$. This proves (2).
The two indicators at $i$ and $\pi(i)$ paired by (1) sum to at most
one. Summing pays the batch.

More generally use two independent site subsets per block in place of
$\{x\},\{y,w\}$, with the corresponding local inequality. If the two
subsets are disjoint within every block, joining the first completely
to its matched second subset works whenever all those rows are
disjoint across the join. The cross graph is bipartite and all
cross-neighbours in a given block are independent. For two boundaries
(1) pairs the blocks in both directions. No hypothesis on the row at
$p_i$ was used.

## 3. A common resource can cover incompatible choices

Use the eight edges above or restore $xv$ in any blocks, checking row
legality. For a derangement $\pi$ add the four edges of
[08 §2](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md#2-coupling-the-two-blocks)
for each $j=\pi(i)$, ignoring repetitions,
$$
                      y_iv_j,\quad y_it_j,\quad v_iy_j,\quad v_iu_j.     \tag{3}
$$
Take a simple graph $\Gamma$ on the blocks. For each edge choose
one direction $i\to j$ and add $w_i z_j$. All listed cross edges
must have disjoint endpoint rows. The cross edges in (3) run between
types $\{y,u\}$ and $\{v,t\}$. In any one other block the possible
neighbour sets are contained in $\{v,t\},\{y,u\},\{y\},\{v\}$ for
sources $y,v,t,u$, respectively. Each is independent. The new edges
have separate endpoint types $w,z$, form another bipartite graph
and give at most one neighbour in any other block at a fixed vertex.
This checks all triangles, including for two-cycles.

For each large trace as in §2 take nonnegative charges $a_i(I)$,
now at least one for any available $x,z,u,w,t$, and at least two
for any available pair $xz,uw,xw,xt$. Fix a nonnegative function
$f$ on independent sets of $\Gamma$ with $f(\varnothing)=0$.
Require the **joint** inequalities
$$
 |I|+\sum_i a_i(I)+f(A)\le c
 \quad\text{whenever } A\text{ is independent in }\Gamma
 \text{ and both } z_i,w_i \text{ are available for all } i\in A .     \tag{4}
$$

**Transfer theorem.** This gives a triangle-free graph of order $N+r$
with independence number at most
$$
                C+\max_{A\text{ independent in }\Gamma}(|A|-f(A)).   \tag{5}
$$

For the proof, first allow $1+a_i(I)$ per block. The only possible
overruns are $yv$ and $xzuw$, by at most one each. Indeed the pairs other
than $yv$ touch a charged site. The triples are
$xzu,xzw,xzt,xuw,zuw,yuw$ and possibly $xvt$, all containing a
twice-charged pair. The only four-set is $xzuw$.
A choice $yv$ leaves just $x,z,w$ at its successor. Remove the
successor's one-unit allowance to pay for that double. Successors
are distinct and cannot themselves be doubles. The only possible
overruns there are $zw,xzw$, again by at most one, since $xz,xw$ cost two.
Every residual overrun therefore uses both $z,w$. The set $A$ of
such indices is independent in $\Gamma$. Apply (4) for this $A$.

For example give block $i$ a nonempty set of resource labels $L_i$
and put $f(A)=|\bigcup_{i\in A} L_i|$. It suffices that the remaining
deficit after all private charges cover that union whenever those
pairs are simultaneously available. This counts a shared loss once.
The cap follows if every independent $A$ has union size at least
$|A|$. There is no condition on the union of blocks forced to be
incompatible. The inequality (4) may be checked in different regions
of the trace space with different charges, provided the rows and
edges remain fixed. [Examples §4](Examples.md#4-the-exact-shared-resource-formula)
attains (5) even after optimisation over **all** cross edges.

## 4. Controls against 08

The following uses [08 §§2–5 at the pinned commit](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md)
with its **original** rows. For nine edges and just (3), let $n_i$
be the number of available anchors and put
$$
 h_i=\max(n_i,[\text{some }u,w,t\text{ available}]),\qquad
 s_i=[\text{some }u,w\text{ available}].
$$
Then $\sum|S_i|\le r+\sum(h_i+s_i)$. Taking an anchor excludes
$y,v$ and leaves at most $1+s_i$ on $u,w,t$. Without anchors and
with at most one of $y,v$, the latter three sites contribute at most
$h_i+s_i$. A double $yv$ spends the unit saved at its distinct
successor which can take only $x,z,w$, of size at most $h_j+s_j$.

With 08's disjoint parts, missing any row among $X,X',U,W,T$ costs
one private unit, missing both anchors costs two, and missing either
$U$ or $W$ costs one unit on the assigned label. Thus the private
deficits cover $h_i$ and the remaining deficits cover each **distinct**
active label once. If $\lambda$ labels are used, repetitions cost at
most $r-\lambda$, giving $C+r-\lambda$. For a subset of $a$ repairs,
retain the two contacts $y_i o_j,v_i p_j$ to an unrepaired successor.
A double there saves the same unit from the old pair. In 08 the
remaining old links are paid by their own private deficits. This
gives $C+a-\lambda$.

On 08's host every pair across the repaired $xzuw$ sets shares
an exterior neighbour in $Z_*$, so no allowable cross edges break
their union. The planted $B$-shore exterior of size $c$ loses the
$\lambda$ used neutrals and two anchor hits per repaired block.
Take all $4a$ sites and the $r-a$ old roots. This attains
$c-\lambda-2a+4a+r-a=C+a-\lambda$ for any cross edges. The largest
number of distinct labels obtainable from nonempty menus is their
maximum matching size $\nu$ (represent each used label once, or
extend a maximum matching arbitrarily). Thus the optimum is exactly
$C+a-\nu$. The new examples change the prescribed rows. In particular
they do not contradict the lower witness for those original menus.

## 5. Which part of a walk is paid?

For a walk owing $d=k+1$ deletions, a successful batch with $r=d$
has order $|P^*|+7r=N+d$. For $r>d$ restrict away the surplus.
For $r<d$ the remaining debt is $d-r$ and further work must be on the
actual output or use a new simultaneous proof. One cannot add local
one-deletion gains computed on different old exteriors. In the sharp
examples, all individual repairs are verified back on $J_i$.

The test in §1 preserves $J^*$ induced. A single local repair keeps
$J_i$ induced. Neither promises to preserve all of $H$. For comparison,
retaining $H$ and adding copies with multiplicities $m_x$ succeeds
exactly when $|I|+\sum_{x\in I}m_x\le C$ for every independent set of
$H$, by projection and taking all copies. This is the unchanged-side
test of [Batches §§1–3](../12-synthesis/Batches.md), where the
representative argument of [07 §3](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md#3-three-representatives-even-after-dense-additions)
can supply a transversal under its concentration and expansion
hypotheses. On a rewired graph one would need its own estimates.

There is also a direct hybrid test. After installing the sites on
$J^*$, give exterior point $x$ another $m_x$ independent copies in
the output, including all its new site contacts. Join classes completely
on old exterior edges. The graph stays triangle-free by projection.
The test in §1 works verbatim with $|I|$ replaced by
$|I|+\sum_{x\in I}m_x$, rejecting any trace above $C$ even with
no sites. Indeed all copies over the support can be taken at once.
Thus (1) or (3) can pay the boundaries and simultaneous copies if
the corresponding trace budgets, including the small-trace cutoff,
use this weight throughout. The order is $N+r+\sum_xm_x$.
This requires one joint budget even if separate copy tests pass.

An arbitrary comparison may change even $J^*$, for example via the
fresh restrictions in [Live §1](../../Traces/Live.md). No assertion
of ambient safety is used for an independent set after rewiring.

**Outstanding implication.** The paid walk counts deleted vertices.
It supplies neither a packing of $d$ disjoint alternating boundaries
surviving in a common terminal signing nor the joint rank bounds
and legal cross contacts on one sign. Even with such a packing the
four local bipartite tests alone have not been shown to imply a
successful cover with freely chosen rows. The local tests can use
other boundaries exclusively. [Examples §2](Examples.md#2-safe-cap-and-local-outside-tests)
shows exactly what is lost. If comparing signs, first maximise over traces separately
for each entire construction, then take the better answer. Failure
for prescribed rows or both signs of one signing leaves open other
signings, other live routes and arbitrary comparison at order $N+d$.

## 6. Reproduction and status

**Source.** The refreshed `research/rr-12-synthesis` on
[Drefetr/open-math-agents](https://github.com/Drefetr/open-math-agents)
was `c2abbfcc9dec9371162213c0e5f47e5d15284953`, identical to the
reference (zero commits and files changed). The target
`research/rr-20-batch` was absent at inspection. Git transport failed
TLS verification. The isolated sparse source snapshot and the separate
pinned reports were read through the GitHub connector and checked
against their blob IDs. In particular [Sources.json](../12-synthesis/Sources.json)
pins 08 at `dd0059c3ada9317763f59f975de792e24661c448` and 07 at
`e077088376417b29c0a609f8863c92d523abf7b3`. The only delivered path is
`RamseyRelative/Parallel/20-batch/`.

**Paper proof.** Sections 1–5 and [Examples.md](Examples.md) give
the arguments. The live version there uses the seed and walk inputs
of 08. The finite examples omit the seeds. All graph inputs, marker
choices, rows, cross edges and lower witnesses are specified there
and generated deterministically in [check.py](check.py).

**Finite checks.** From the repository root use Python 3.10+ with
assertions enabled. The first Python invocation runs the new checks.
For a transcript comparison include the pinned 08 script. If needed
first fetch `research/rr-08-batch` from the fork for its Git object.

~~~sh
set -eu
here=RamseyRelative/Parallel/20-batch
tmp=$(mktemp -d)
python3 -B "$here/check.py" > "$tmp/result"
old=dd0059c3ada9317763f59f975de792e24661c448
git show "$old:RamseyRelative/Parallel/08-batch/check.py" > "$tmp/control.py"
test "$(git hash-object "$tmp/control.py")" = 90280ef62dae7cc61ab7bbfc9d8ade9c84b8e985
python3 -B "$tmp/control.py" >> "$tmp/result"
diff -u "$here/Checks.txt" "$tmp/result"
~~~

[Checks.txt](Checks.txt) is the actual Python 3.12.16 output.
Its last four lines are the original 08 replay.

* The exact solver agrees with direct triangle and independence
  tests on 881 legal row inputs, 14,096 full graphs (two exterior
  points and two two-site blocks at cap four). It separately rejects
  the conflicting singleton clauses in §1.
* Both site graphs are checked on every independent mask. The
  `ports` runs maximise the score in Examples §3 over masks compressed
  by the selected cross endpoints and use of $Q$, for $2\le d\le6$.
  The score deducts the label once if present and needed.
* The explicit signed models for $d=2,3$ have 374 and 576 vertices.
  The code checks marking, K₄ exclusion, both signed sides, the
  planted local tops, projected losses, row legality and the rank
  tests on 42-point private parts by exact deletion recursion.
  The lists use every simple $\Gamma$ oriented from smaller to larger
  index and every vector of nonempty subsets of the $d$ free labels.
  The checker verifies the allowed pairs and the lower witnesses
  at every independent active set, including overlapping labels.
  For singleton choices it also tests the complement-colouring rule.
* For two blocks, `port0` and `port1` refer to (7) without and with
  $M_0$, and `empty` to Examples §5. The exact cover on the **planted**
  exterior traces rules out smaller budgets. The displayed edges pass
  these clauses, and the paper upper bounds cover all other traces.
  The code does not enumerate all safe sets of the large hosts or
  simulate a paid walk.

**Lean.** No new Lean theorem or axiom is claimed. The transfer
arguments and sharpness proofs are on paper. The scripts are
independent finite checks with no solver assumptions. No numerical
endpoint or certificate is changed.
