# 18 · Whole-side blockage and the common exterior contact

**The unrestricted one-step comparison holds if a single exterior label
belongs to every missing-pair near on one side.** In particular it holds
when $p$ has degree two with second neighbour $q$, with **every** legal
pattern of contacts at $q$. Neither saturation nor a Ramsey-gap estimate
is needed. Section 1 gives an explicit graph of order $N+1$. In the
two-overlap case it keeps the exterior induced.

**On the unchanged side there is a pentagon obstruction.** Suppose $p$
has the specified degree two and $q$ is off all four link rows. Under
saturation, blockage forces a five-cycle through a retained matching
edge, with the other three vertices in $P$. Every exclusive contact of
$q$ in the non-spoke shore forces its own such cycle avoiding $q$.
Section 3 gives the exchange and stronger trace tests. Section 4
restricts all other contact patterns in the simultaneous problem.

**Open here.** I have neither a genuine simultaneously blocked pair under
four-way saturation nor an exclusion of all such pairs. The comparison
theorem bypasses this question for degree-two $p$. It does not say that
either old side embeds as an induced subgraph. A gain of one pays debt
one. No iteration to order $N+d$ for arbitrary debt $d$ is proved.

## Setting and indexing

Use a finite K₄-free host of safe cap $C\ge4$, with the ambient bare
edges and triangles forbidden in a safe set. Keep the ambient marking
on $F$ of order $N$. A fixed good signing splits every surviving
triangle. Each actual side $H$ keeps all bare edges and one colour.
It is triangle-free and its independent sets are safe, so
$\alpha(H)\le C$. No edge minimization is made.

Write $a_0,a_1$ for the retained spoke endpoints, $d_0,d_1$ for the
other shore. Write $j=1-i$ throughout. The edges on the six sites are
$$
 rp,\quad ra_0,\quad ra_1,\quad a_0d_1,\quad a_1d_0 .
$$
Thus $a_i d_i$ is **missing**. In the
[07 table](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md)
replace $c_i$ by $d_{1-i}$ and its row accordingly. Alternation forces
the two constant opposite spoke colours. Bareness of $rp$ excludes
all contacts from $p$ to the link.

Let $P$ be the remaining labels, $J=H[P]$, and $A_i,D_i,E$ the
respective exterior rows of $a_i,d_i,p$. Put $b=C-1$, $m=b-2$.
The root gives $\alpha(J)\le b$. Use **all** independent sets of sizes
$b,b-1,m$ as tops, nears and lower traces. Each link row is independent
and hits every top, each shore union hits every near and
$A_i\cap D_j=\varnothing$. For the hit tests use the safe insertions
of the root and one link vertex or two shore mates, as in
[Split](../../Alternating/Split.md). All trace lists are sign-specific.
After rewiring we check triangle-freeness and independence directly.

For either shore union $B$ put $Z=P-B$. Then $\alpha(J[Z])\le m$.
Saturation means the minimum size of a bipartite subset of $Z$ hitting
all tops is finite and equals $2m$. The two classes each have size
$m$, and there is no independent outside top transversal. The main
fixed-side question imposes saturation on both shores of both signs.

## 1. A comparison from a common point

**Theorem.** Work on just one side. Suppose $q\in P$ belongs to every
near missing $A_i\cup D_i$, for both $i$. The families may be empty.
There is a triangle-free graph on $N+1$ vertices with independence at
most $C$. The only row information needed is the preceding link tests,
matching disjointness and this common-point condition.

Put $M=H-\{r,p\}$ and $K=M-q$. An independent set in $M$ takes at
most two link vertices by the matching. A single link vertex excludes
a top and two shore mates exclude a near. Consequently $\alpha(M)\le C$
and **every** independent $C$-set of $M$ is
$$
 \{a_i,d_i\}\cup I,\qquad |I|=b-1,\quad
 I\cap(A_i\cup D_i)=\varnothing .
$$
All contain $q$, so $|K|=N-3$ and $\alpha(K)\le b$. In the original
degree-two case every such $I$ must contain $q$, since otherwise $p$
could join. Equivalently one can adjoin $p$ to any independent set
of $K$. This is the only place the degree assumption is needed for
the comparison. In particular one can also use a common point for
a larger $E$.

### A disjoint pair in K

If $(A_0\cap A_1)-\{q\}$ or $(D_0\cap D_1)-\{q\}$ is empty, the
corresponding two link vertices $u,v$ have disjoint closed
neighbourhoods in $K$. They are nonadjacent, have different matching
partners and share no exterior neighbour there. Use the
[four-cycle repair](../../Folding/Critical.md#2-a-four-cycle-repair-and-rigidity-under-changing-one-vertex)
over $K$ with successive rows
$$
 \{u\},\quad \{v\},\quad N_K(u),\quad N_K(v).
$$
Consecutive rows are disjoint and each is independent. Taking an
opposite pair excludes a closed neighbourhood, which hits all
independent $b$-sets of $K$ by maximality. This proves the cap and
the order $N-3+4$. This construction keeps $K$ induced. It only
guarantees the old exterior on $P-\{q\}$.

### Two common contacts in different shores

Otherwise take
$$
 x\in(A_0\cap A_1)-\{q\},\qquad
 y\in(D_0\cap D_1)-\{q\}.
$$
The matching puts $x$ outside both $D$ rows and $y$ outside both
$A$ rows. In particular $x\ne y$. With $N$ denoting open neighbourhood
in $J$ in this display, choose $L,U$ as follows.

| Case | $L$ | $U$ |
| --- | --- | --- |
| $q\notin N(x)$ | $N(x)$ | $\{x\}$ |
| $q\notin N(y)$ | $\{y\}$ | $N(y)$ |
| Both see $q$ | $\{y\}\cup (N(x)-(N(y)\cup\{q\}))$ | $N(y)-\{q\}$ |

Either applicable row suffices. Each set is independent and avoids
$q$. By independence of the original rows $N(x)$ avoids the $A$
shore union, and $N(y)$ avoids the $D$ union. Hence $L$ avoids the
$A$ union and $U$ avoids the $D$ union. **Common neighbours of $x,y$
off $q$ are kept in $U$ alone** in the last line, so adding $y$ to
$L$ is legal.

The union hits every top. The first two cases use a closed
neighbourhood. In the last case a missed top omitting $q$ could
gain $y$. A missed top containing $q$ contains neither $x$ nor $y$.
Replace $q$ by both. They are nonadjacent by triangle-freeness at
$q$, and all their other neighbours were excluded. Either outcome
contradicts $\alpha(J)\le b$.

Use the first path of [Boundary §4](../../Alternating/Boundary.md)
over $M$. Its three vertices in order see
$$
 \{a_0,a_1\}\cup L,\qquad \{q\},\qquad \{d_0,d_1\}\cup U.
$$
These are independent rows disjoint on consecutive sites. Each hits
every $C$-set of $M$ by its displayed form. Taking both ends leaves
only $P-(L\cup U)$, of independence at most $b-1$. Thus the output
has order $N-2+3$ at cap $C$, keeping even $M$ induced. In terms of
the old $H$ with $E=\{q\}$ we may use $r,p$ as the first two vertices,
but $r$ now acquires $L$. This distinction matters for blockage.

### What rigidity would have imposed

This also explains the contradiction starting from an arbitrary
comparison failure. Then $\alpha(K)=b$ (otherwise add two disjoint
edges). An edge deletable at cap $b$ leaves its ends at distance at
least three, giving the closed-neighbourhood repair. Any pair already
at that distance also pays. Moreover every vertex must have a unique
possible neighbourhood over the other vertices by Critical §2. In
particular changing $N_K(u)$ to $N_K(u)\cup\{v\}$ in the disjoint
case is a forbidden alternative. Thus both same-shore overlaps would
be compulsory, and the path settles exactly that remaining case.

For another way to see the pressure, an empty mixed family already
pays by [Split §1](../../Alternating/Split.md) and the two distinct
completions in [Transversals §1](../../DegreeThree/Transversals.md).
Hence hypothetical comparison failure forces $q$ off all link rows.
For any matched edge $wt$, if $Q=N_J(q)$ misses the row at $w$,
replace $t$ by $q$ in $K$ and join $q$ also to $w$. This is triangle-free.
It has cap $b$ since every $C$-set of $M$ uses $q$ and one endpoint of
$wt$. Uniqueness would force $Q$ to equal the row at $t$. But a mixed
near at $w$ contains $q$ and hits that row by the other shore test.
This is impossible. These rigidity deductions are conditional on
failure of **arbitrary** comparison, never on fixed blockage.

## 2. Exact tests on the unchanged side

A new neighbourhood must be independent and meet every independent
$C$-set in $H$. This is also sufficient. Below $\mathcal B(S)$ denotes
all independent $b$-sets of the indicated induced graph. For **general**
$E$, put
$$
 T=H[P\cup\{d_0,d_1\}],\qquad
 U_0=H[(P-E)\cup\{a_0,a_1,d_0,d_1\}].
$$
They have cap $b$ by adjoining $r,p$ respectively. Here is the complete
07 §1 table in the crossed matching convention. Use all independent
exterior traces of the given size avoiding the indicated rows.

| Exact site part | Size in $P$ | Avoid |
| --- | --- | --- |
| $r$ | $b$ | nothing |
| $p$ | $b$ | $E$ |
| $r,d_i$ | $b-1$ | $D_i$ |
| $p,a_i$ | $b-1$ | $E,A_i$ |
| $p,d_i$ | $b-1$ | $E,D_i$ |
| $a_i,d_i$ | $b-1$ | $A_i,D_i$ |
| $r,d_0,d_1$ | $m$ | $D_0,D_1$ |
| $p,a_0,a_1$ | $m$ | $E,A_0,A_1$ |
| $p,d_0,d_1$ | $m$ | $E,D_0,D_1$ |
| $p,a_i,d_i$ | $m$ | $E,A_i,D_i$ |

The matching including $rp$ bounds occupancy by three. The link tests
exclude single links alone and pairs of shore mates alone. All
remaining possibilities are listed. Write $\mathcal M_i$ for the near
traces in the mixed line $a_i,d_i$. Every such trace meets $E$.

* **Using $r$.** Test maximal independent $I$ in $T$ against
  $\mathcal B(U_0)$ and every $\{d_i\}\cup M'$ for $M'\in\mathcal M_i$.
  The neighbourhood is $\{r\}\cup I$. The tests cover precisely the
  remaining lines and enlargement in $T$ only helps.
* **Omitting $r$.** Test **all** independent transversals $I$ of
  $\mathcal B(T)$ inside $T$. Each hits the mixed line too by replacing
  $a_i$ there with $r$. If $I$ avoids $E$, use $\{p\}\cup I$.
  Otherwise adjoin every $a_i$ with $I$ avoiding $\{d_j\}\cup A_i$,
  and test the result on $\mathcal B(U_0)$. Those are all remaining
  compatible sites. Enlarging $I$ first could forbid one of them.

These are the two exhaustive tests of 07 §2. For site independence
three the new neighbourhood has to hit every independent triple of
old sites as well. This forces $p$ (otherwise take it and one missed
end of each matching edge), hence excludes $r$, then forces some $d_j$
by the triple $r,d_0,d_1$. Without an independent outside hit on
the $D$ shore it cannot use both $d$'s. Thus
[06 §4](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md)
asks for an independent $X\subseteq P-(E\cup D_j)$ hitting all tops
with $X\cup D_i$ hitting all nears. Necessity uses the $r$ and
$r,d_i$ lines and sufficiency uses $\{p,d_j\}\cup X$. The full tests
retain site independence four too.

### Three cases over a single smaller graph

Now $E=\{q\}$, so $U_0=K$. Put $R=T-q$ and
$$
 F_i=\{d_j\}\cup(A_i-\{q\}),\qquad B_q=N_H(q)\cap V(R).
$$
**Exact criterion.** In each row seek an independent $I$ in $R$.
All three rows require $I$ to hit $\mathcal B(R)$. Further tests
on $R$ are given below. To hit sets avoiding $X$ means to hit all
independent sets of the specified size disjoint from $X$.

| Neighbourhood | Additional conditions |
| --- | --- |
| $\{r\}\cup I$ | Hit the $(b-1)$-sets avoiding $F_i$ for each $i$, and the $(b-2)$-sets avoiding $F_0\cup F_1$ |
| $\{p\}\cup I$ | Hit the $(b-1)$-sets avoiding $B_q$ |
| $\{q,a_i\}\cup I$ | $q\notin A_i$, $I$ avoids $B_q\cup F_i$, and hits the $(b-1)$-sets avoiding $F_j$ |

Here the absence of an independent outside hit on the $A$ shore
excludes a fourth choice $\{q,a_0,a_1\}\cup I$. Indeed its exterior
part would hit every top and avoid both $A$ rows. Without that
hypothesis include this choice when independent, requiring only
the common top test on $R$.

For the first row it suffices to hit $\mathcal B(K)$ in $R$.
Every mixed $C$-set contains $q$, and replacing $q$ by $p$ gives
a $p$ line with exactly the same $K$ part. Thus one may discard
$q$ from any solution using $r$. Expanding $\mathcal B(K)$ according
to the selected $a$'s gives the row. The second is exactly the test
on $\mathcal B(T)$. For a candidate omitting $r,p$, adjoin $p$ if
$q$ is absent. With $q$ present but no $a_i$, replace $q$ by $r$
as in the first row. With $q,a_i$ present only $\mathcal B(K-a_i)$
needs testing, since $q$ covers the mixed line and every $r$ line
through $q$. The other $r$ lines project to $\mathcal B(R)$.
This proves the third row and the variant with both $a$'s. One may
maximize $I$ **after** the indicated exclusions.

## 3. Off all four rows

Here $q$ sees no link on this sign. Write $Q=N_J(q)$. The following
two exchanges show what fixed blockage costs.

**Starting at $q$.** The candidate $\{r\}\cup Q$ misses exactly the
mixed lines and their copies with $q$ replaced by $p$. Indeed any
missed $p$ line permits the reverse swap, producing a $C$-set of $M$.
Thus an independent augmentation in $R$ anticomplete to $Q$ need
only hit
$$
 \{d_i\}\cup(M'-\{q\})\qquad (M'\in\mathcal M_i,\ i=0,1).
$$
This includes solutions of site independence four.

**Starting at a matched edge.** For $a_i d_j$ try
$W_i=\{p,d_j\}\cup A_i$. Its only misses are
$\{r,d_i\}\cup M'$ and $\{a_i,d_i\}\cup M'$ for
$M'\in\mathcal M_i$, directly from the table. Thus blockage requires
both mixed families to be nonempty. It also forces a miss after
**every** independent augmentation compatible with $W_i$.
For example take
$$
 y\in Q\cap(D_j-D_i),\qquad Y=N_J(y)-\{q\}.
$$
Then $Y$ is independent off $D_j$ and hits all $M'\in\mathcal M_i$.
Otherwise replace $q$ by $y$ in $M'$. The new near avoids $A_i,D_i$
since $y\in D_j$ and $a_i d_j$ is retained. It misses $q$, impossible.
If $Y$ is anticomplete to $A_i$, adjoining it works. Otherwise each
edge $zx$ with $z\in Y$, $x\in A_i$ gives a pentagon
$$
 a_i,\ x,\ z,\ y,\ d_j,\ a_i
$$
in $K$. The intermediate vertices are distinct by disjointness of the
matched rows and simplicity. We can in fact require $z$ on a mixed
trace by restricting $Y$ to its points on such traces.

**Pentagon theorem.** Assume $Q$ meets both shore unions. Blockage
forces a pentagon in $M$ through some retained matching edge.
Indeed any exclusive $D$ contact in $Q$ gives the preceding pentagon
in $K$. Otherwise take $y\in Q\cap D_0\cap D_1$ and
$x\in Q\cap A_i$ for some $i$. They are distinct, and now
$a_i,x,q,y,d_j,a_i$ works. In particular the absence of such a cycle
on just one sign suffices for fixed extension on that sign. In the
disjoint $D$ case even the absence in $K$ suffices.

Here is where saturation supplies the contact premise. We have
$m\ge2$ under the four hypotheses. Indeed each link row meets the
opposite shore union or is itself an independent outside transversal.
Such a common contact sees the two endpoints of a missing pair,
so its incident edges to them are marked. At any link vertex the
two signs therefore require distinct exterior neighbours. Together
with $r$ and both opposite link vertices this gives degree at least
five. A host neighbourhood is safe by K₄-freeness and marking, so
$C\ge5$. Now for each shore $q\in Z$, and $N_{J[Z]}[q]$ is bipartite
of size at most $m+1<2m$. A top missing it must contain a neighbour
of $q$ in the shore union or could gain $q$. Also $q$ has a neighbour
inside $Z$, since at least one of the two disjoint maximum colour
classes omits it and dominates it. If that neighbour is unique, it
and $q$ belong to every saturated support in opposite classes.

### A stronger exchange at the same edge

Suppose $y\in D_0\cap D_1$ misses $q$. Again $Y=N_J(y)$ is independent
off $D_j$ and hits $\mathcal M_i$ for either $i$. Otherwise adding
$y$ gives a top missing $A_i$ (and $y$ was absent by $D_i$).
Hence in a blockage such a $y$ forces pentagons through **both**
matches. If two different common contacts $y,y'$ both see $q$,
the union of their neighbourhoods off $q$ still hits $\mathcal M_i$.
Otherwise replace $q$ by both to get a top missing $A_i$. If neither
gives an edge to $A_i$ from those neighbourhoods, blockage forces
an edge *between* the neighbourhoods. This gives a pentagon through
$d_j$ using $y,y'$ and the ends of that edge.

For any single independent $Y$ above there is a finer cut test.
Let $X=A_i$. Use as requirements all tops and all nears avoiding
$D_i$. They meet $X\cup Y$ since an $X$-free requirement is mixed.
Keep $X\cap Y$ and discard all requirements hit by it. On $Y-X$
and $X-Y$ draw arrows

* from $Y$ to $X$ for each $J$ edge,
* from $X$ to $Y$ for co-occurrence in a remaining requirement.

Start at all $Y$ points in $X$-free requirements. Keep reachable
$Y$ and unreachable $X$ points, as well as the common points. The
result is independent by the first arrows. A missed requirement
must have a reachable $X$ point and no $Y$ point by the second arrows.
Thus either the selected row with $p,d_j$ works or there is a directed
path from a mixed trace to a point of a $Y$-free requirement. In the
single common-contact case with $Y=N_J(y)$ and $q$ nonadjacent to
$y$, that final requirement is a top through $y$ or
can be enlarged to one by $y$ (a near avoiding $D_i$ cannot contain
$y$). This gives a trace condition beyond the mere existence of
a pentagon.

## 4. All legal contacts and both signs

Retain $E=\{q\}$. The exact tests in §2 still apply. At a matched
edge start from $\{p,d_j\}\cup(A_i-\{q\})$. Every miss contains
$q$. The only possible lines are the mixed line with $a_i,d_i$,
the $r,d_i$ line and the $r$ plus top line. A mixed near must use $q$.
An $r,d_i$ near omitting $q$ would also be a mixed near, and a top
omitting $q$ would miss $A_i$.

If $q\notin A_i$ the original matched-edge calculation still holds
without any other restriction on $q$. In particular
$$
  q\in D_i,\quad q\notin A_i
       \quad\Longrightarrow\quad \{p,d_j\}\cup A_i
       \text{ extends the whole side}.
$$
Indeed $\mathcal M_i$ is then empty. This conclusion needs neither
saturation nor absence of independent outside hits. If $q\in A_i\cap D_i$
only the top line can miss the trimmed candidate. Such a top has $q$
as its sole $A_i$ contact. In the actual host adding $r,a_i$ forces
a triangle $a_i q z$ on that top with $a_i z,qz$ of the opposite
colour. The contact $a_iq$ is marked via $d_i$. There is no bare
violation, and no triangle through $r$ or inside the top. Any triangle
at $a_i$ must use the only chosen-colour contact $q$ since the top
is independent on this side. Thus failure here needs an opposite
edge in an actual trace. No trace was transferred.

**Consequences for a fixed signing blocked on both sides.**

1. A non-spoke contact of $q$ must be paired in that sign with
   the spoke endpoint of the missing edge. The two edges to $q$ are
   marked through the link edge. In particular no bare link contact
   at $q$ is possible, since one of the two signs makes that endpoint
   a non-spoke.
2. At most one such non-spoke incidence exists across the two signs.
   On one side a common contact for a missing pair cannot see either
   remaining link vertex on that side by triangle-freeness on the
   retained matching. Across signs the two missing pairs would share
   a link endpoint, assigning its marked edge to $q$ both colours.
   Thus in this case the other sign has at most one further contact,
   at its remaining spoke endpoint. With no non-spoke incidence every
   contact has its endpoint's root-spoke colour.
3. If $q$ misses all four rows on both signs, the compulsory misses
   include all four mixed families, the pentagons of §3 on both
   signs under saturation, and failure of every row of §2 on each
   sign separately. A pentagon or a mixed near is only a necessary
   witness. Neither by itself establishes blockage.

**Optional reversal.** Reversing just the four root spokes keeps
every triangle split, since the two shores have opposite spokes.
If both sides must also stay blocked after reversal, every contact is
a non-spoke incidence for one choice. Thus $q$ either sees no link
in $F$ or sees precisely both endpoints of one missing pair on its
missing sign. This extra quantifier is separate from the fixed-signing
conclusion and says nothing about other live routes.

### A further saturation restriction

Here is a strict expansion test valid even for arbitrary $E$.
Let $B$ be a shore union and $W$ one link row of the opposite shore.
For independent $X\subseteq Z-W$ with $N_Z(X)$ independent, where
neighbourhoods are in $J$ restricted to the indicated target, one has
$$
 W\cap B\subseteq N_B(X)
      \quad\Longrightarrow\quad |N_B(X)|\ge |X|+1 .
$$
Under four-way saturation, [07 §4](https://github.com/Drefetr/open-math-agents/blob/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked/README.md)
gives $|W|\le m-2$ and the weak bound $|N_B(X')|\ge |X'|$
for every $X'\subseteq X$ by its closed-neighbourhood exchange.
Only $|W-B|<m$ and that weak bound are needed here.
The bipartite set $(W-B)\cup N_Z(X)$ has size below $2m$.
Take a top $I$ missing it. Then
$(I-N_B(X))\cup X$ is independent and misses $W$. Thus
$|I\cap N_B(X)|\ge |X-I|+1$. The neighbours in $B$ of $X\cap I$
lie off $I$ and provide the other $|X\cap I|$ points.

For example, with $q$ off all rows, if $Q$ has exactly two points,
one must be inside and one outside each shore union by §3. They
either hit opposite shores exclusively or one is a common contact
and the other off both unions. In the latter case the shared
missing-pair overlap cannot be a singleton, by taking $X=\{q\}$
in the strict bound.

## 5. Finite evidence and reproducibility

**Paper and code have different scopes.** Sections 1–4 are proofs,
with the cited 07 inputs for the extra expansion test. There is no
Lean formalisation of these results here, no new axiom, no trusted
solver verdict and no numerical endpoint change.

[The ten inputs](cases.json) are explicit **abstract one-side**
controls. In each, exterior indices run from 0 to $n-1$, $q=0$,
and the rows are $A_0,A_1,D_0,D_1$. The six-site edges are as above,
with $E=\{0\}$. They were selected to exercise different branches
of the arguments. They do not certify an ambient signing or four-way
saturation. The planted families in 07 §3 and the synthesis are
positive controls only. A leaf at $p$ already pays by
[Batches §1](../12-synthesis/Batches.md).

[check.py](check.py) lists every independent set of each input, checks
the exact table against the actual $C$-sets and tests every possible
independent new neighbourhood directly. It compares existence with
both 07 tests and the reduced cases, retaining the fourth possibility
where applicable. It checks the 06 equivalence under its hypothesis,
counts site independence three and four separately, computes outside
minima by pairs of independent sets, and builds and checks the
comparison graphs on the actual labels. In the transcript the 07
counts are successful inputs, not counts of all extensions. The
reduced $qa$ column includes the optional two-$a$ case.

* In **nonmax-q-a** the unique extension uses
  $\{a_0,q,3,8\}$ and has site independence four. Its part in $T$
  is nonmaximal. Restricting to maximal inputs before appending
  $a_0$ would give the wrong answer.
* In **off-blocked** all 366 independent neighbourhoods fail.
  Both shores have outside bipartite transversals and neither has
  an independent one. Both minima are 2, below the required 4.
  The comparison uses $x=5$, $y=7$, both adjacent to $q$ and to 2.
  It keeps 2 only on the $U$ side, illustrating why shared
  neighbours matter. **On-blocked** has no outside bipartite
  transversal on either shore. These separate the abstract tests
  from the unrestricted comparison, leaving the common-host question open.
* **Off-q-a** admits just two extensions, both of site independence
  four. **Reversed** exchanges the two shores at the root of this
  same abstract example and admits both site independence values.
* In **pentagon-cut** both mixed families occur, $Q$ meets both
  shore unions and neither matched pentagon occurs in $M$. There
  are 14 extensions with site independence three and 80 with four.

Run from the repository root with Python 3.12. The actual transcript
is [Checks.txt](Checks.txt).

~~~sh
set -eu
here=RamseyRelative/Parallel/18-blocked
out=$(mktemp)
python3 -B "$here/check.py" > "$out"
diff -u "$here/Checks.txt" "$out"
rm "$out"
~~~

**Provenance.** The refreshed source **research/rr-12-synthesis**
was [c2abbfcc9dec9371162213c0e5f47e5d15284953](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953),
identical to the reference, zero ahead and zero behind with no changed
files. Git HTTPS transport failed certificate verification. The GitHub
connector supplied an isolated branch and a local sparse snapshot
of the readings, including the pinned 07 and 06 reports linked above.
The target **research/rr-18-blocked** was absent and created at that
source. Changes are confined to **RamseyRelative/Parallel/18-blocked/**.
