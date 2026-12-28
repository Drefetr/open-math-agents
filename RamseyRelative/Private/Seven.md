# Direct repair without a three-site core

The [pivot](Pivot.md) uses a path at cap $b$ followed by a
four-cycle at cap $b+1$. The same seven-site graph allows a
more general test. It can succeed even if **no** three new
vertices can be added to the fixed exterior at cap $b$, allowing
any edges to the exterior and any triangle-free graph on the
three vertices.

## 1. An exact three-rank test

Use a triangle-free $J$ on $P$ with $\alpha(J)\le b$. Put seven
sites $x,y,z,u,v,w,t$ over $J$, with edges
$$
     xy,\ yz,\ xv,\ zv,\ yt,\ uv,\ vw,\ wt,\ tu.
$$
Here $v$ is a new site. The old root has already been discarded.
Write $A,Y,A',U,V,W,T$ for their respective rows in $P$. Require
each to be independent and rows at the ends of every displayed
edge to be disjoint. These are the exact triangle conditions.

Let $A,A'$ be anchors, so both hit the tops and their union hits
the near sets. Put $K=U\cup W$. Then the following conditions
are necessary and sufficient for cap $b+1$.

| Exterior rank | Each listed union must hit every independent set of this size |
| --- | --- |
| $b$ | $K,\ Y\cup U,\ Y\cup W,\ Y\cup V,\ V\cup T$ |
| $b-1$ | $K\cup A,\ K\cup A',\ K\cup Y$ |
| $b-2=C-3$ | $K\cup A\cup A'$ |

Indeed independent pairs involving $x$ or $z$ are covered by
the individual anchors. The other pairs are $uw,yu,yw,yv,vt$.
The independent triples containing $x,z$ pass by the joint anchor
condition. The others are $xuw,zuw,yuw$. The sole independent
four-set is $xzuw$, and no larger set exists. For each independent
set of sites, precisely its exterior row union is unavailable.
This proves both directions without any assumption on the
other sign. The lower-rank test is the requirement that $K$
meet every $(C-3)$-set **outside the anchors**.

A useful search order picks $Y,V$ first. They are independent
outside the anchors and their union must hit all tops. This only
requires a bipartite transversal. In the residual case, where
no independent one exists, every such choice has an edge between
its two parts. Next pick $U,W$ independently off $V$, each
covering the tops missing $Y$. Test their union $K$ on the three
ranks. Finally find an independent $T$ off $Y\cup K$ hitting
the tops missed by $V$. The order of tests does not impose any
extra constraint.

In [Pivot §1](Pivot.md#1-the-private-top-lemma), the rows were
$Y=L,\ U=N_J(q),\ V=L-\{q\},\ W=\{q\}\cup(A-U)$ and
$T=B-(U\cup L)$. In the general test $V$ need not be contained
in $Y$, and $Y$ need not hit all tops. These changes allow the
following example.

## 2. Using a single shared centre in the remaining case

Here is a sufficient test in the actual host. Keep the original
anchors $A,A'$ and opposite rows $D,D'$ of [Pivot](Pivot.md),
with $D$ at $c$. Suppose $A\cap D=\{h\}$. Define
$$
 Y=D-\{h\},\qquad
 V=\{j\in P:\ cj,hj\text{ both have the opposite colour}\}.
$$
The set $V$ is independent even in the host since its points
are common neighbours of $c,h$. No point of $V$ sees $a$ by
K₄-freeness. Assume $V\cap A'=\varnothing$, automatic if no
mixed-colour common contacts occur across the shores. Then $Y,V$
are independent outside both anchors. Every top missing $Y$
contains $h$ and meets $V$, by the opposite witness at $c$.
Thus the first step of §1 works even if **no independent
transversal** exists there.

Take a point $q$ outside the anchors and let $N=N_J(q)$.
The following conditions suffice.

* The distance in $J$ from $q$ to $h$ is at least three, and
  $N_J[q]$ misses $V$.
* Some independent $T$ disjoint from $A\cup N_J[q]\cup Y$
  meets all tops missed by $V$.

In particular $T=D'$ works when $D\cap D'=\varnothing$ and
$N_J[q]\cap D'=\varnothing$. For these clean and disjoint rows,
failure forces the whole region outside the anchors to lie
within distance two of $h$ or within distance one of $V\cup D'$.

**Proof.** Use the following two rows, which may overlap.
$$
 U=(A-N)\cup\{q\},\qquad W=N\cup\{h\}.
$$
They are independent, including at $h$ by the distance condition.
Both miss $V,T$ and both contain $h$. Every top hits $K=U\cup W$
via $A$, and a top missing $Y$ hits both $U,W$ via $h$. The
remaining top checks hold by the hypotheses on $V,T$.
Every near set missing $K=A\cup N_J[q]$ could gain $q$ to
make a top missing $A$, impossible. Finally a $(b-2)$-set
missing $K\cup A'$ could gain $q$ to make a near set missing
both anchors. This proves the last test. No membership of $q$
in an original row is required.


## 3. A separation for arbitrary three-site methods

On $0,\ldots,8$ take edges
$$
      03,04,05,08,13,17,23,24,28,36,56,57,68,78.
$$
We concatenate labels to denote sets. The graph is triangle-free
with $b=4$ and tops $0126,0267,1458,3458$. Its entire list of
independent top transversals splits into
$$
        \{25,125\},\qquad\{46,146,467\}.
$$
Two sites in any cap-four extension must each have such a row.
If adjacent, the rows must be disjoint. If nonadjacent, their
union must hit all independent triples. Neither possibility
occurs inside either displayed class, including for repeated
rows. In the first class all rows meet and $347$ avoids their
union. In the second all meet and $358$ avoids their union.
Thus three sites are impossible by pigeonhole.

Nevertheless the following seven rows pass §1.

| Site | $x$ | $y$ | $z$ | $u$ | $v$ | $w$ | $t$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Row | 25 | 0 | 46 | 14 | 8 | 347 | 2 |

This gives 16 vertices at cap five, preserving all nine exterior
vertices and all their adjacencies. The two exterior points $0,8$
are adjacent. Together they hit every top.

For comparison the abstract original rows $A=25,A'=46,D=125,
D'=146$ with $E=37$ satisfy both same-shore conditions, the
retained matching and the two near families hit by $E$. This
example concerns the reach of core constructions on a fixed
exterior. It does not claim these rows come from a genuine
simultaneously blocked signed host.

## Checks

[seven.py](seven.py) verifies the independent site sets, the
rank lists and three-site impossibility, and constructs the
output and checks it directly. It also checks both choices of
pivot on the [failed middle-row example](Middle.md#4-a-unique-row-can-defeat-the-path-test).

The same script uses §2 on the ten [signed contact controls](../Shared/Checks.txt)
from the previous study. It obtains 78 directed constructions, seven
in each of the two opened variants and eight in each other host.
It constructs the seven sites, checks triangle-freeness and verifies
the unchanged exterior directly. The large cap checks use the proof
and the original compressed safety controls.
