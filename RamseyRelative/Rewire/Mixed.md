# Freeing one guard opposite a mixed star

Assume the one-bare alternating root of the [pair test](../Alternating/Pair.md).
Fix a sign and write $K=H-v$, $W=\{a,a',c,c'\}$ with shores
$\{a,a'\},\{c,c'\}$ and retained matching $ac',a'c$. Use the exterior
$P=V(K)\setminus(W\cup\{p\})$ of order $N-6$ and the rows
$A_w=N_K(w)\cap P$. In particular write $E=A_p$, $R=A_{c'}$.
A bar denotes an opposite-sign row. A star is an independent set
hitting every independent $C$-set of $K$.

Suppose we have a mixed star $S=\{a,c\}\cup L$, $L\subseteq P$.
The following repair keeps $S$ as one new neighbourhood. It needs
only the two exterior sizes $C-1,C-2$ **after** certifying $S$.
It gives a repair on the previously blocked blue side of both
[mixed examples](../Blockage/MixedExample.md). The test has
explicit hypotheses and concerns this choice of new neighbourhoods.

## 1. A repair using one row and one deletion

Call a maximum of $K$ containing $a,c$ and omitting $p$ an $ac$-set.
Every independent $C$-set off $p$ has link part $ac$ or $a'c'$,
since otherwise $v$ could be adjoined safely. In particular each
$ac$-set meets $R$ by the same-shore test at $c,c'$.

Form the available row and the subrow avoiding all guards
$$
 B=R\setminus(A_{a'}\cup L),\qquad B_0=B\setminus E.
$$
If $B_0$ meets every $ac$-set, use $S$ and $\{p,a'\}\cup B_0$
with no deletion. Otherwise choose $g\in B\cap E$, delete $pg$,
and give the two adjacent new vertices neighbourhoods
$$
 S,\qquad D=\{p,a',g\}\cup B_0.
$$

**Exact test for this choice.** The repair works precisely under
all three conditions below.

1. Every $ac$-set missing $B_0$ contains $g$.
2. No $ac$-set $Z$ has $E\cap Z=\{g\}$.
3. No independent $(C-1)$-set $Z$ of $K-p$ missing $S$ has
   $E\cap Z=\{g\}$.

The two neighbourhoods are disjoint. Both are independent after
the deletion, since $R$ is independent and the only conflict with
$p$ in the selected row was $g$. The first condition is exactly
the old hitting test for $D$. All newly independent sets contain
$p,g$, so $D$ hits them. Dropping $p$ from a new $(C+1)$-set
gives an old maximum off $p$ touching $E$ only at $g$. It cannot
contain $c'$ because it contains $g$, so it is an $ac$-set. Dropping
$p$ from a new $C$-set missing $S$ gives exactly a witness to the
third failure. Both implications reverse by adjoining $p$ after
deletion. This proves the test. In condition 3 the link part is
empty or $\{a'\}$, so only exterior sizes $C-1,C-2$ occur. The
argument also applies with $a,c$ interchanged.

In particular one can intersect the residual $ac$-sets in condition
1 with $B\cap E$, then discard the singleton contacts certified by
conditions 2 and 3. This finds **all** usable guards for the
displayed construction. The two smaller ranks used to certify a
general pair need never be recomputed for this step.

## 2. A path forced by a failed guard

Fix $g$ as above. Suppose an $ac$-set $M$ satisfies
$M\cap R=\{g\}$. Let $Z$ witness failure of condition 2 or 3.
In the difference graph
$$
 U=M\setminus Z,\quad V=Z\setminus M,\qquad F=K[U\cup V]
$$
at least one of these alternatives holds.

* **Contact path.** A component meets both $E\cap U$ and $R\cap V$.
  The path between these sets has odd length. For failure of
  condition 2 the whole difference graph lies in $P$.
* **Opposite triangle.** Some $y\in (M\cup Z)\cap P$ other than
  $g$ lies in $\bar A_a\cap\bar A_{c'}$.
* **Separate components.** Condition 3 fails. One component contains
  $a,c$ and meets $E\cap U$. A different component meets both
  $R\cap V$ and $L\cap U$. In this second component the two parts
  have equal size and the path between the indicated sets lies
  in $P$. Swapping this component into $M$ gives another $ac$-set
  meeting $L$ fewer times.

Here a path uses actual edges of the chosen side. The triangle
alternative uses the other side on the same exterior labels. In
particular, for an $M$ minimising $|M\cap L|$ among **all** $ac$-sets
the last alternative is impossible. It is also impossible whenever
$M$ misses $L$.

### Proof

For any union $X$ of components of $F$, put
$d(X)=|X\cap U|-|X\cap V|$. Replacing $X\cap U$ by $X\cap V$ in
$M$ preserves independence, including against the common part.
Hence $d(X)\ge0$. The sum over components is zero in case 2 and
one in case 3. In case 3 both $a,c$ lie in the unique component
of difference one. Indeed, swapping any balanced component into
$M$ gives a maximum still missing $p,c'$, which must contain
both $a,c$. No balanced component can remove either. If $a'$ is
in $V$ it is in the same component as $c$ by the edge $a'c$.

Suppose the contact path does not exist. Let $X$ be the union of
components meeting $E\cap U$ and $Y$ the union meeting $R\cap V$.
They are disjoint. Swap $X$ into $M$, remove $g$, and insert both
$p,c'$. The size is $C+1-d(X)$. The swap removed all other
$E$-contacts since $Z\cap E=\{g\}$. It introduced no $R$-contact,
and $M\cap R=\{g\}$. Thus the only possible edge of $K$ in the
result is $ac'$. This edge is marked. If $d(X)=0$ the ambient safe
cap requires a triangle through that edge, since every triangle
uses an edge of the chosen side. Its other two edges have the
opposite colour, and the third vertex must be in the displayed
exterior union. This proves the second alternative.

It remains that $d(X)=1$. Now $Z$ witnesses case 3 and $X$ includes
the component of $a,c$. All of $Y$ is balanced. Swap $Y$ in
the reverse direction into $Z$, remove $g$, and insert $p,c'$.
The result has size $C$. All other $R$-contacts have been removed,
no $E$-contact has been introduced, and $a$ has not been introduced
either. Thus it is independent in $K$. As $Z$ missed $S$, the
required contact with $S$ must lie in $Y\cap U\cap L$. Its
component lies in $P$ and meets $R\cap V$ by definition. Swapping
just this component into $M$ loses a contact with $L$ and gains
none, proving the last assertion.

**A sufficient condition independent of the trace lists.** If
$R=\{g\}$ with $g\in E\setminus(A_{a'}\cup L)$ and
$\bar A_a\cap\bar A_{c'}=\varnothing$, there is always a repair
using at most one deletion. In the presence of an $ac$-set use
$pg$ because neither path alternative is possible. If there is
none, the unchanged construction in §1 works.

## 3. Controls

Run `python3 -B RamseyRelative/Rewire/mixed.py` from the repository
root. [The replay](mixed.py) checks the following repairs on blue
by enumerating independent sets of the **output** graphs. Here $S$
is the unique original star avoiding $p$ in each cited example.

| Cap | Deleted edge | Second neighbourhood $D$ | New independent $C$-sets in the edited old graph |
| ---: | --- | --- | ---: |
| 7 | $20,16$ | $1,8,11,16,20$ | 3 |
| 8 | $24,17$ | $3,7,12,16,17,24$ | 6 |
| 8 | $24,20$ | $0,5,10,15,20,24$ | 14 |

At cap seven the other orientation tries $g=15$.
The $ac$-set $M=\{0,3,6,8,15,16,18\}$ meets $R=A_1$ only at
$15$, and $Z=\{5,6,7,8,11,15\}$ misses $S$ and meets $E$
only at $15$. The contact path can be the single edge $16,5$.

The two other alternatives also occur. Use the indicated root
and matching, with $va,va'$ retained on this sign. In each example
the bare edges are exactly the list given, and the marked edges
are the four spokes, the four link edges and any specified extra
edges. All letter labels are distinct.

* At cap five use bare edges $vp,pg,gc',a'z$ and opposite-colour
  edges $ay,c'y$. Take $S=\{a,c\}$ and
  $M=Z=\{a,c,g,y,z\}$. The difference graph is empty. The triangle
  with third vertex $y$ is essential to the failure.
* At cap six use bare edges
  $vp,pg,gc',pe,ex,xa,et,tc,hj,hc',za'$. Take $S=\{a,c,j\}$,
  $M=\{a,c,g,e,j,z\}$ and $Z=\{g,h,x,t,z\}$. The two components
  are the path on $a,x,e,t,c$ and the edge $h,j$.

These examples concern failure for this choice of guard and
neighbourhoods. The replay checks ambient safety, the marking,
triangle-freeness and the stated witnesses directly. It also
recomputes the exact test and path implications on the induced
restrictions in [the mixed controls](../Blockage/Mixed.md).
The last column requires at least one $ac$-set missing $B_0$.

| Extra centres | Mixed stars | Oriented guard trials | Repairs | Repairs with nonempty residual family |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 3,328 | 2,418 | 1,966 | 132 |
| 2 | 12,156 | 8,902 | 8,758 | 92 |

Trials can repeat a host or a star. The controls certify no
universal assertion about the remaining mixed configurations.
