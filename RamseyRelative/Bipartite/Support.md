# Using a marked anchor contact at the lower rank

Use the [direct construction](../Private/Seven.md) on the chosen
exterior $J=H[P]$, with anchors $A,A'$ at $a,a'$ and rows $D,D'$
at $c,c'$. The missing cross edges are $ac,a'c'$. Put
$Z=P-(A\cup A')$. Tops, near sets and lower traces in $J$ have
sizes $b=C-1,b-1,b-2$ respectively and are independent. All
witness arguments below concern the original signed host.

## 1. A bipartite transversal at three ranks

Take any $h\in A-A'$ with $ah$ marked. Define
$$
 B_a(h)=\{j\in P:aj,hj\text{ both have the opposite colour}\},
 \qquad W=N_J(h),\qquad U_0=\{h\}\cup B_a(h).
$$
$W$ is independent by triangle-freeness and $B_a(h)$ is even
host-independent by K₄-freeness at the edge $ah$. Thus $U_0$ is
independent in $J$. Their union $K_0=U_0\cup W$ meets

* all tops,
* every near set missing either $A$ or $A'$,
* every lower trace in $Z$.

In particular $K_0\cap Z$ is a bipartite transversal of the
**entire** $C-3$ family outside the anchors, for each such $h$.

**Proof.** Tops are maximal since $\alpha(J)\le b$. A near set
missing $N_J[h]$ can gain $h$ to make a top. It cannot miss $A'$.
If it misses $A$, the new top has sole $A$-contact $h$. Inserting
the old root and $a$ into this top must fail safety. The only
possible obstruction is a triangle $ahj$ with both other edges
of opposite colour. Indeed there is no bare contact, and a triangle
at $a$ avoiding $h$ would be monochromatic. Hence the original
near set hits $B_a(h)$.

A lower trace in $Z$ missing $W$ can also gain $h$. Now the near
set obtained misses $A'$ and has sole $A$-contact $h$. Insert
the old root and **both** $a,a'$. The same triangle is necessary,
since the two anchors are host-nonadjacent and $a'$ has no chosen
contact in the near set. This proves the claim.

One may trim $B_a(h)$ to any subset meeting the tops with sole
$A$-contact $h$ and the near sets with sole $A$-contact $h$
missing $A'$. Only these two families used the witness.

## 2. Direct integration

Choose $h\in A\cap D$, so $ah$ is marked and $h\notin A'$ by
the retained matching. Set $V=D-A$. Then $V$ misses $K_0$.
Independence of $D$ handles $N_J[h]$. A point of $B_a(h)$
cannot see $c$ since this would give a K₄ with $a,c,h$.

Use $W=N_J(h)$ as above. The following conditions suffice for a
repair preserving $J$.

1. An independent $Y\subseteq Z$ hits the tops missing $V$ and
   the tops containing $h$.
2. An independent $U\supseteq U_0$ off $V$ hits the tops missing
   $Y$. The trimmed version of $U_0$ in §1 is allowed.
3. An independent $T$ off $Y\cup U\cup W$ hits the tops missing $V$.

Indeed any top missing $W$ contains $h$ by maximality. Any near
set missing $K=U\cup W$ gains $h$ to become a top hit by $Y$.
The point hit is in the near set since $h\notin Z$. Together
with §1 these give exactly the remaining tests of
[Seven §1](../Private/Seven.md#1-an-exact-three-rank-test).

When $A\cap D=\{h\}$, every top missing $V$ contains $h$.
Thus $Y$ need hit **only** tops through $h$, and disjointness
from $W$ in condition 3 is free by trimming $T$. For example,
$U=A\cup B_a(h)$ works if independent, and one may use
$T=D'-(U\cup W\cup Y)$ whenever $D'$ avoids $B_a(h)\cup Y$.
The witness $B_a(h)$ can again be trimmed. These are sufficient
conditions. Existence of a suitable $Y$ for every host would
already contradict the [simultaneous example](Example.md) if
also required to cover all tops missing $V$.

## 3. What can prevent even the first outside bipartite transversal?

Fix a link vertex $c$ and call the chosen sign red. On
$U=N_G(c)\cap P$ write $X$ for red marked spokes and $X'$ for
blue ones. Put $R=X\cap A$ and $S=X'\cap A'_{\rm blue}$, the
red and blue shared centres at $c$. Both are host-independent.
The following candidate lies outside $A\cup A'$.

* Keep the bare spokes at $c$, and $X-R$.
* Include each $y\in X'\cap Z$ for which some $x\in R$ has
  $xy$ blue.

If a top misses this candidate, it contains $x\in R$ and
$y\in X'\cap A'$ with $xy$ blue. In fact its only chosen
contacts at $c$ are in $R$. Safety forces a triangle there with
one endpoint $x\in R$ and the other a blue spoke $y$ since
$R$ is host-independent. The point $y$ must lie outside $Z$
and cannot see $a$ by K₄-freeness. This is a mixed contact
on $a'c$. The reversed statement holds for blue.

**Local alternative.** If no outside bipartite top transversal
exists at this shore on either sign, either at least one such
mixed top occurs or $c$ has **at least ten marked exterior
contacts**, including at least two centres of each colour.
In particular the bound applies without a trace search when
all common contacts across the shores have equally coloured spokes.

**Proof.** In the absence of the mixed tops, each candidate
hits all tops on its sign. Each must contain an odd cycle in
that sign. Bare spokes are isolated inside $U$. A red odd cycle
avoids $R$, with at least three blue spokes since red spokes
are red-independent. Each of these blue spokes sees a member
of $R$ in blue. Two consecutive blue spokes need distinct
witnesses in $R$ since $G[U]$ is triangle-free. Also the cycle
uses a blue spoke outside $S$ since $S$ is host-independent.
The blue cycle has the reversed properties. Thus there are at
least three spokes of each colour and at least one noncentre
of each colour.

The remaining small local assertion uses [support.py](support.py).
For six through nine contacts, fix the two spoke classes up to
interchange and fix both centre subsets up to permutations
within the classes. Generate every simple odd cycle of each
colour avoiding its centres, forbidding consecutive own spokes
or consecutive opposite centres. There are respectively
0, 24, 1,816 and 63,960 ordered cycle pairs. Reject shared
edges and host triangles. For every opposite spoke on each cycle
try each possible witness edge to a centre of the cycle colour,
in the opposite edge colour. An existing legal edge suffices.
No pair survives. This finite proof uses only necessary local
conditions and has no cap or order parameter.

The ten-contact example in the script shows sharpness for
the **local edge cover** rule alone. On each sign it checks
all $3^7$ assignments of the non-forbidden contacts to omitted
or either independent part. None covers every opposite edge.
This makes no claim about realising all those edges on top
traces or forbidding other exterior labels.

## Reproduction

Run `python3 -B RamseyRelative/Bipartite/support.py` at repository
root. The script also tests §1 over the 2,906 order-ten hosts
from [Centres](../Private/Centres.md), recomputing marking,
K₄-freeness, both sides and the safe cap. Over all directed
choices it checks 72 top, 496 near and 912 lower incidences.
In 248 lower incidences the opposite witness is needed because
the open neighbourhood misses the trace.
