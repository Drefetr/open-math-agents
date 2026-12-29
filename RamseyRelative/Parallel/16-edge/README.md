# Deleting xv with both anchor rows fixed

**Requiring $Y=T=\varnothing$ can rule out every repair.** For arbitrarily
large safe caps there are K₄-free signed hosts satisfying all four
outside bipartite hypotheses, with no independent outside transversal,
on which $T$ must be nonempty even allowing arbitrary $Y$. This holds
for both anchor orders on both shores of both signs. Yet $xv$ deletion
works in all eight cases with $Y$ empty. Allowing $Y$ to vary, the
[minimum size of $T$ is exactly one](Pivot.md) in every case. In fact one other assignment
per case works on the original graph and after **any** single edge
deletion, and $T$ is necessary throughout. See the
[construction and proof](Separation.md).

This answers the restricted question in
[Batches §5](../12-synthesis/Batches.md) negatively.
**The unrestricted universal implication remains open.**
The [one-centre theorem](Pivot.md) gives four free rows passing
**every test avoiding $v$** on at least four of the eight orders.
It gives an exact splitting test for a further family of completions.
The [ambient contact test](Contacts.md) gives all ranks except possibly
the lower one at the minimum of 18 marked link-to-exterior incidences.
There it also gives full repairs under extra conditions on bare contacts.
Sections 2–3 give the general last-row test and other sufficient
conditions.
The results are paper proofs with separate finite controls. There
is no new Lean formalization.

## 1. Site sets and bounds

Use the [alternating root](../../Alternating/Split.md) in a finite
K₄-free host of safe cap $C$. A safe set contains no bare edge and
no triangle. Mark edges in ambient triangles and keep that marking
on the terminal set $F$ with a single signing splitting every
surviving triangle. The root has just one bare neighbour $p$ and
four marked neighbours inducing the alternating cycle in $F$.
On one sign keep the bare edges and its part of the split marking.
Let $N=|F|$. Removing those six labels leaves $P$ with induced
graph $J$ on that sign. Write $b=C-1$, $m=C-3$ for $C\ge4$. The three lists are
**all** independent sets in $J$ of sizes $b,b-1,m$, called tops,
nears and lower traces. The root gives $\alpha(J)\le b$.
Let $A,A'$ be the fixed ordered signed rows of one shore, and
$D,D'$ the other rows with $AD',A'D$ retained link edges.
Each original link row is independent and hits all tops. Each shore
union hits all nears. These are the original safe insertions with
the root. Put $B=A\cup A'$, $Z=P-B$. An outside transversal is a subset of
$Z$ hitting every top. The signed row $E$ of $p$
hits all nears avoiding $A\cup D$ by adjoining $p$ and the two
endpoints of the missing link edge otherwise. In particular we
make no leaf assumption.

Use the rows $A,Y,A',U,V,W,T$ on $x,y,z,u,v,w,t$. Delete only
the site edge $xv$, keeping $xy,yz,zv,yt,uv,vw,wt,tu$.
The triangle conditions are exactly independence of the seven
rows and disjointness on each remaining edge. Writing $R_i$ for
a row, the largest independent set with a given independent site
part $I$ has size
$$
 |I|+\alpha\left(J\left[P-\bigcup_{i\in I}R_i\right]\right).
$$
It must be at most $C$. Empty and singleton site parts pass by
the exterior bound. For two, three or four sites this is exactly
coverage of the top, near or lower list respectively by the row
union. We only use independence in the output graph,
which has order $N+1$ and keeps $J$ induced.

Any new independent site set must contain $x,v$. Their only possible
additional site is $t$. Thus the new sets are $xv$ (paid by $A$)
and $xvt$ (a near test). Here are all sets of size at least two.

| Size | Independent site sets after deletion |
|---|---|
| 2 | $xz,xu,xv,xw,xt,yu,yv,yw,zu,zw,zt,uw,vt$ |
| 3 | $xzu,xzw,xzt,xuw,zuw,yuw,xvt$ |
| 4 | $xzuw$ |

The neighbourhood of a site is independent, including the exterior
row. This gives the following bounds from the new degrees.

| Site | $x$ | $y$ | $z$ | $u$ | $v$ | $w$ | $t$ |
|---|---|---|---|---|---|---|---|
| Maximum from degree | $C-1$ | $m$ | $C-2$ | $C-2$ | $m$ | $C-2$ | $m$ |

The original anchor rows also have size at most $m$ since each
ambient link vertex has three boundary neighbours and its entire
neighbourhood is safe by K₄-freeness. In the case of no independent
outside transversal anywhere they have size at most $m-1$. Indeed
each missing pair must have a shared signed contact, since otherwise
the opposite row already avoids the anchor union by retained-edge
disjointness. Apply this to the other sign to find a marked contact
omitted from the current row at each link.

Now $V$ may use $A-A'$, while $Y$ still avoids $B$. The bipartite
top transversal $Y\cup V$ has size at most $2m$. The four-set
$xzuw$ and disjointness from $U\cup W$ give
$$
 \alpha(J[(V\cup T)\cap Z])\le m-1,\qquad
 |V-A|\le m-1,\qquad |T-B|\le m-1 .
$$
If the outside bipartite minimum is $2m$, every repair therefore
uses $V\cap A$, and some top missed by $Y$ meets $V$ only inside
$A$. Otherwise $Y\cup(V-A)$ is an outside transversal of size
at most $2m-1$. The old contradiction for the whole $Y\cup V$
no longer follows. No saturation is used elsewhere.

## 2. An exact test with V last

The test uses only the single-sign graph, its cap and the unedited
anchor guarantees. Empty lists impose no demands.

1. Choose an independent $Y\subseteq Z$. Call a top active if it
   misses $Y$. Choose independent $U,W$ each hitting every active
   top, allowing overlap. Put $K=U\cup W$.
2. Require $K$ to hit every top, every near missing **at least one**
   of $A,A',Y$, and every lower trace in $Z$. Choose any independent
   $T$ off $K\cup Y$.
3. Put $R=P-(A'\cup K)$. Form the following demands, all projected
   to $R$.

$$
 \begin{split}
 \mathcal F={}&\{I\cap R:I\text{ top},\quad
     I\cap Y=\varnothing\ \text{or}\ I\cap T=\varnothing\}\\
 &{}\cup\{I\cap R:I\text{ near},\quad
             I\cap(A\cup T)=\varnothing\}.
 \end{split}
$$

The fixed choice extends exactly when some independent subset of
$J[R]$ meets all of $\mathcal F$. This subset is $V$. It may
overlap $A,Y,T$. An empty demand kills that choice. One may discard
superset demands and try only maximal independent sets of $J[R]$,
since enlarging the last row there can only help.

**Proof.** Among pairs avoiding $v$ only $yu,yw,uw$ need testing.
The triples containing $x,z$ use the joint anchor guarantee. The
other triples avoiding $v$ give the three near conditions on $K$,
and $xzuw$ gives the lower condition. These are exactly steps 1–2
with the triangle conditions away from $v$. The neighbours of $v$
forbid $A',U,W$. After $xv$ the remaining demands come precisely
from $yv,vt,xvt$. The site-set formula proves both directions.

Thus a finite certificate of failure can use every passing choice
in steps 1–2 together with, for every maximal independent set in
its last domain, a missed demand. Alternatively branch on an unmet
demand, trying every member and deleting its closed neighbourhood
from further choices. Failure of every branch is exact since every
completion must use one of those members. A negative answer for a
host must cover all eight ordered cases of the same signing. The
[reference implementation](check.py) keeps even nonmaximal choices.

## 3. Two centres and the common-neighbour condition

Write $N(q)$ for the open neighbourhood in $J$ and $N[S]$ for
the closed neighbourhood of a set. For two distinct $q,s\in Z$
**at distance at least three in $J$** (including infinite distance) set
$$
 Y=\{q,s\},\quad U=N(q)\cup\{s\},\quad
 W=N(s)\cup\{q\},\quad K=N[\{q,s\}].
$$
The rows $Y,U,W$ are independent. The neighbourhoods are independent
by triangle-freeness, and adding the opposite centre requires
$N(q)\cap N(s)=\varnothing$.

**Correction to the first revision.** Nonadjacency alone was
insufficient. On a path $q$--$h$--$s$, the old $U$ would contain
the edge $hs$. This is the same common-neighbour issue independently
identified for a different construction in
[14 §3](https://github.com/Drefetr/open-math-agents/blob/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows/README.md).
The unqualified clique and cardinality conclusions have been withdrawn.
[Pivot §4](Pivot.md) gives tests also for the shorter distances.

Each of
$Y\cup U,Y\cup W$ contains a closed neighbourhood, so hits all
tops by maximality. A near missing $K$ could gain both centres,
exceeding $b$. A lower trace in $Z$ missing $K$ could gain $q$ to
a near outside both anchors. This pays every test in steps 1–2
for any independent $T$ off $K$. The following give concrete
choices without a search over four arbitrary rows.

**First choice.** Let $V_0$ be any independent top transversal
off $A'$ and let $T_0$ be independent and hit all nears missing
$A\cup V_0$. The old $D,E$ qualify, regardless of overlap.
If $Z-N[V_0\cup T_0]$ contains such a pair, take $V=V_0,T=T_0$.
The remaining tests hold immediately. If the two centres occur
in exactly the same tops, $Y$ may also be emptied, since a top
missing $N(q)$ must contain $q$ and hence $s$ (and conversely).
Consequently universal failure requires that every two distinct
points of $Z-N[V_0\cup T_0]$ have distance at most two in $J$,
for every admissible pair of rows on every ordered orientation.

**Second choice.** Let $L$ be an independent top transversal off
$A'$, for instance $D$. Take the centres in $L\cap Z$ at distance at least three. Set
$$
                   V=L-\{q,s\},\qquad T=A'-K.
$$
Here $Y\cup V=L$. This works exactly when every top missed by $V$
and every near missed by $A\cup V$ has an $A'$ contact outside
$K$. In particular it works if both centres miss $N(A')$, the
union of open neighbourhoods of the points of $A'$. Failure forces any two distinct
points of $(L\cap Z)-N(A')$ to have a common neighbour
for **every** such $L$. This condition uses no assumption on $E$.
More generally for these fixed centre rows every possible last
row $V$ has $L=Y\cup V$ independent off $A'$ since $V$ avoids
$K$. Hence one can instead enumerate such $L$ containing $q,s$
and test arbitrary independent $T$ off $K$ on the two residual
lists, exactly within this template.

There is a smaller obstruction when $A\cup L$ hits all nears.
Draw $q\to s$ between distinct vertices of $L\cap Z$ if some top,
or some near missing $A$, meets $L$ just at $q$ and has all its
$A'$ contacts in $N(s)$. For the displayed $T=A'-K$, a pair fails
exactly if at least one of its two arcs occurs. Indeed every
remaining trace hits $L$ at a centre. A trace containing both
cannot lose any $A'$ contact, and one containing just $q$ can
lose contacts only to $N(s)$. Every arc witness has at least two
neighbours of $s$ in the trace. Otherwise replace its unique such
neighbour (an $A'$ contact) by $s$, producing a top missing $A'$
or a near missing both anchors. Thus failure even in this small
family forces an arc over every pair at distance at least three.
Neither this nor the distance test proves failure of the full §2 search.

## 4. Symmetries and positive controls

The unique degree-four site $v$ is fixed in the original graph.
Its four neighbours have identical-neighbourhood classes $\{x,z\}$
and $\{u,w\}$ with other neighbours $y,t$ respectively. The full
group has order eight, generated by the two twin swaps and the
interchange of the two classes together with $y,t$. Preserving
the anchor pair leaves only the two independent twin swaps, hence
order four (order two if the anchors are ordered and fixed).
The five deletion orbits and their additional sets are as follows.

| Orbit | Representative | New independent sets |
|---|---|---|
| $xy,yz$ | $xy$ | $xy,xyu,xyw,xyuw$ |
| $xv,zv$ | $xv$ | $xv,xvt$ |
| $yt$ | $yt$ | $yt,yvt$ |
| $uv,vw$ | $uv$ | $uv,yuv$ |
| $wt,tu$ | $wt$ | $wt,xwt,zwt,xzwt$ |

In particular $uv$ cannot be identified with $xv$ while preserving
the anchor pair. Every deletion keeps the old independent sets and
relaxes a different disjointness condition. There is no inference
from one failed deletion to the others.

**Size and colour families.** For both [Host §6](../12-synthesis/Host.md)
and [Hybrid §4](../12-synthesis/Hybrid.md) the following is the
parametric row witness of [Batches §4](../12-synthesis/Batches.md).
It applies to signs $0,1$, anchor shores $0,1$, with either index
at $x$ and the other at $z$. In each old class take the first two
available units for $V$ and three further units for $U=W$, and
put $Y=T=\varnothing$. Use ordinary bulk points, unattached target
fillers and whole leaf units in path classes. In the anchor path
class use the type attached to $x$ for $V$ and the type attached
to $z$ for $U$. On the other shore use type zero. Fix any ordering
of the classes and candidates, skipping units already used or
conflicting inside the row being filled.

The pool estimates in Batches give these choices for all sufficiently
large parameters. $V$ avoids $A'$ and $K=U=W$ avoids $V$. At rank
$b-i$ for $0\le i\le2$ at most $i$ units in the dominant old class
are missed. Thus $V$ hits tops and nears, $K$ hits all three ranks,
and §2 passes. Extra classes in the lifted versions cannot dominate.
This uses the original proofs for the host and its unit estimates.
The check below enumerates the corresponding unit omissions.
[Separation §§6–7](Separation.md) gives separate exact rows for the
new family, including all other single deletions.

## 5. Reproduction and scope

From the repository root run

~~~sh
set -eu
here=RamseyRelative/Parallel/16-edge
out=$(mktemp)
python3 -B "$here/check.py" > "$out"
python3 -B "$here/plant.py" >> "$out"
python3 -B "$here/pivot.py" >> "$out"
python3 -B "$here/contacts.py" >> "$out"
diff -u "$here/Checks.txt" "$out"
~~~

[Checks.txt](Checks.txt) is the actual Python 3.12.16 output.
There are no third-party dependencies or solver assumptions.

* [check.py](check.py) enumerates the site sets, all $7!$ permutations
  and the five-unit checks above. It compares the last-row reduction
  with direct enumeration from the edges for all labelled triangle-free
  graphs on three and four vertices with $\alpha\le3$ at $C=4$,
  all independent ordered anchor rows satisfying their original
  tests and all remaining rows. For each anchor choice it compares
  passing four-row choices and the complete lists of legal completions.
  The 47 exterior graphs are abstract test data. For an additional
  exact instance use the function `solve(n, edges, C, a, z)` with
  vertices numbered from zero, edges in increasing endpoint order and
  integer bitmasks for the two anchors. Its internal assertions check
  the input conditions. The test is exponential.
* [plant.py](plant.py) constructs the entire prescribed part of
  Separation at the local test parameters $n=1600,f=650,d=54$,
  which allow six helper blocks and all required slots. It recovers
  marking from triangles, checks their splitting and K₄-freeness,
  and tests the two planted tops and the full induced near matching
  in each of the eight cases. Each such matching represents $2^{908}$
  simultaneous choices. The 24,040 vertices precede random separation.
  These local parameters exercise the gadgets only. They are not
  a finite instance of the asymptotic cap theorem. Its global
  existence and upper bound are proved in [Separation](Separation.md).
* [pivot.py](pivot.py) checks the common-neighbour correction,
  the single-centre reduction and its simultaneous reassignment of
  contacts. See [Pivot §5](Pivot.md) for its input domain.
* [contacts.py](contacts.py) independently enumerates the local
  profiles through four marked contacts and at five opposite two
  fours as described in [Contacts §2](Contacts.md).

**Provenance.** The refreshed source
[research/rr-12-synthesis](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953)
was exactly `c2abbfcc9dec9371162213c0e5f47e5d15284953`, with no
changes from the reference. The new branch `research/rr-16-edge`
started at this commit. Work is confined to
`RamseyRelative/Parallel/16-edge/`. A Git TLS certificate error
required the GitHub connector. The local sparse mirror used
hash-checked source blobs, with the older reports read separately
at their [ledger](../12-synthesis/Sources.json) revisions.

| Reading | Commit |
|---|---|
| [05 §§1–2](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/README.md) | d94f64daa44176a1e20a841d37a1109aca40dbdd |
| [06 §§2–3](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md) | a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b |
| [10 §§1–2](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/OneContact.md) | d8d38a180ba66ceec495bfb402b9f3c55756da1d |

The unresolved implication asks whether the four outside bipartite
hypotheses force §2 to succeed for at least one sign, shore and order
when all five rows vary. A counterexample to even the existence of
some single deletion would additionally need the other four orbits.
No conclusion here uses criticality or changes an endpoint or
certificate.
