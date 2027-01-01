# Conditional exchange paid by simultaneous copies

The maximum in [ExchangePlateau](ExchangePlateau.md) can miss
every requested label. Here the obstruction is required **through
prescribed labels**, with one preliminary deletion for the entire
family. If this fails, integer copies give a strict order gain.
A deficit on a selection containing several labels is spent just
once.

There are two conclusions for the same preliminary deletion.
After a common veto almost all the low-price labels can demand
exact conditional optimality even after the veto is undone.
Alternatively, allow individual vetoes and one can pack actual
blockers for arbitrary competing requests, using just one selection
per requesting label. Section 6 specifies the scales and the
distinction between these conclusions.

## 1. The order test

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Safety excludes triangles and bare edges. Fix independent labels
$J$ of size $m>0$. Write $\delta(A)$ for the deficit from $C$
of a largest originally safe set containing $A$. Take $q>b>0$ and
$$
             p=\max_{A\subseteq J}(q|A|-\delta(A)).
$$
One can use any upper bound for $p$. At maximum order every
singleton occurs in a maximum by [CompanionForest](CompanionForest.md),
so $p\ge q$. The small-seed alternative of
[PacketOwners §6](PacketOwners.md) gives $p\le \sigma qm$.

Specify arbitrary, possibly overlapping, regions $Y_i$ outside
$J$. Set $Y_B=\bigcup_{i\in B}Y_i$, $Y$ their full union,
$K=|Y|$, $X=V(G)-Y$. For $D\subseteq V(G)-J$ put
$F(D,B)=(X\cup Y_B)-D$. Fix either intrinsic safety in each
indicated induced graph or frozen safety in $G$. Use the same
choice throughout. Take $h>0$. For each $x\in J$ set
$$
 u_x(D)=\min\left\{b,
       \min_{B,T:\ x\in T}
       \frac{C-|T|+|B|/h}{|T\cap J|}\right\},                     \tag{1}
$$
where $T$ must be safe in $F(D,B)$. A singleton always qualifies.
Each price is nonnegative and nondecreasing under deletions.

**Funded conversion.** For any $D$, delete $Y\cup D$ and give each
label $x$ another $\lfloor u_x(D)\rfloor$ independent twins, with
complete adjacency over surviving old edges. The order increment
at cap $C$ is
$$
          \sum_{x\in J}\lfloor u_x(D)\rfloor-|Y\cup D| .           \tag{2}
$$
Indeed the output is four-clique-free by projection. A safe
selection projects to an intrinsically safe $T$ in $X-D$, since
bare edges stay bare and triangles lift. This also works for
the frozen test. For $A=T\cap J\ne\varnothing$ use $B=\varnothing$
in (1) for each member of $A$. Then
$$
       \sum_{x\in A}\lfloor u_x(D)\rfloor\le
         \sum_{x\in A}(C-|T|)/|A|=C-|T|.
$$
An empty trace uses no extras. This proves (2), including when
$D$ meets regions already paid for.

## 2. One deletion for all vetoes

Suppose no (2) is positive, as required by maximum order. Write
$U(D)=\sum_x u_x(D)$. Fix one $D$ maximizing
$$
                      U(D)-2|D|.
$$
Comparison with the empty deletion and (2) give
$$
 |D|\le K+m,\qquad U(D)\le2(K+m),\qquad
 \sum_x [u_x(D\cup Z)-u_x(D)]\le2|Z|                             \tag{3}
$$
for **every** $Z$ outside $D\cup J$. Indeed $2|D|\le U(D)
\le K+|D|+m$. If a proposed veto increases the sum too much,
continue to the larger objective. At any stage with
$U(D)>|Y\cup D|+m$ the integer construction already pays.

Let $L=\{x:u_x(D)\le b/2\}$. Then $|J-L|\le4(K+m)/b$.
For a common veto $Z$ put $\eta_x=u_x(D\cup Z)-u_x(D)$.
At most $4|Z|/b$ members of $L$ reach the ceiling $b$.
For any other member choose an optimum $(B,T)$ in (1) after
the veto. Write $A=T\cap J$, $l=|A|$, $a=C-|T|$. Then
$$
 a+|B|/h < bl,\qquad 1\le l\le R,\qquad
 R=\max(1,\lceil p/(q-b)\rceil-1).                                \tag{4}
$$
Indeed $a\ge ql-p$. These restrictions are on the **same**
selection that realizes the conditional price.

## 3. Exact optimality after release

For any list $B'$ and any safe $S$ through $x$ in $F(D,B')$,
write $l'=|S\cap J|$. The following inequality holds
simultaneously, even when $S$ uses vetoed points:
$$
 |S|-|T|\le u_x(D)(l-l')+(|B'|-|B|)/h+l\eta_x .                   \tag{5}
$$
Subtract (1) for the chosen post-veto optimum from the lower
bound on the pre-veto price numerator for $S$.

Fix $0<\gamma<1$ and $b\ge2$. Except for at most
$2R|Z|/\gamma$ members of $L$, the price increase satisfies
$\eta_x<\gamma/R$ by (3). Such a label stays below the ceiling.
For every one of these labels, $T$ is a largest safe set
**through $x$ with at least $l$ labels** after undoing $Z$ and
allowing any list $B'$ with $|B'|-|B|\le(1-\gamma)h$ on which
$T$ is still feasible. In particular one may restore any such
number of further regions. This follows from (5) and integrality.
The cardinality condition is automatic when $l=1$, for example
when $p=q$ and $b=q/2$.

In the frozen version one also gets exact Hall matchings.
Take any originally safe $S$ through all of $A$ in the enlarged
host. Project each original conflict of $S\cup T$ onto any
pair across $S-T,T-S$. For every $W\subseteq S-T$, removing
its projected neighbours from $T$ permits inserting $W$ while
retaining $A$. Hence there are at least $|W|$ neighbours.
The resulting matching saturates $S-T$ regardless of the deficit
of $T$. If $W$ contains new labels, (5) even gives the additional
real lower bound
$$
 |N(W)|-|W|\ \ge\ u_x(D)|W\cap J|-(|B'|-|B|)/h-l\eta_x
$$
for $B'\supseteq B$. In particular these tests allow arbitrary
reoptimization of the nonlabel part.

The common objects here are $D$, the veto and the price bounds.
The optimizers $B,T$ can differ with $x$. This conclusion does
not give an unrestricted maximum when $l>1$.

## 4. Whole competing blockers with no private pools assumed

Use the same $D,L$. Take an integer $t\ge1$ with $16t\le b$.
Here each requesting label may use its own veto. For each $x\in L$
and each of its possible post-veto optima below the ceiling,
specify $t$ demands, each a subset $P\subseteq J-A$ with
$$
               (q+1)|P|+(q-b)l-p\ge 2t-1.                         \tag{6}
$$
Demands may repeat or depend on the optimum. A demand asks for
one member $y\in P$ and one actual blocker of $y$ in $T$,
either an original bare neighbour or the two other points of an
original triangle. The assignment of demands is assumed to exist.
For example when $p=q$ and $b=q/2$, any $t$ prescribed single
competitors other than $x$ work, even the same competitor
throughout the whole bank.

**Packing.** One can choose for each $x\in L$ a veto $Z_x$,
a single corresponding optimum and answers to all its demands
with all blocker points distinct globally. The veto sizes can be
bounded by $4t|L|$. No disjointness of the full optima is asserted.

First fix an optimum. In $T$ the minimum number of points hitting
all original blockers of $P$ is at least
$$
             |P|+\delta(A\cup P)-a
                  \ \ge\ (q+1)|P|+(q-b)l-p.
$$
Indeed deleting a minimum cover and adding $P$ retains $A$.
No blocker uses a label because $J$ is independent. Original
safety of $T$ suffices, also for the intrinsic version. By (6)
a greedy choice works for all demands on this optimum, since
at most $2(t-1)$ points have been spent when choosing the last.

Offer every such bundle for every qualifying veto of the stated
size. If simultaneous choice fails, the
[alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma)
gives a nonempty set $Q\subseteq L$ and one set $Z$ meeting all
its offers with $|Z|\le4t(|Q|-1)$. For sets of size less than
$2t$ pad with private dummy points, then replace each dummy in
the hitting set by one real point of its offer. Thus $Z$ avoids
$D\cup J$. Every label of $Q$ must reach the ceiling under
this very veto, since otherwise its optimum supplies an offer
avoiding $Z$. This contradicts
$$
                b|Q|/2\le2|Z|\le8t(|Q|-1).
$$
These optima are exact under their own vetoes and satisfy (5).
The small-increase hypothesis of §3 is **not** automatic for
the individual vetoes in this packing.

## 5. Exact maxima at the singleton price

Use intrinsic ranks in this section. Suppose $p=q$, $q\ge2$, $Y=\varnothing$, and take
$b=\lfloor q/2\rfloor$. For **any** exterior deletion $Z$ let
$a_x(Z)$ be $C$ minus the largest intrinsic safe size through $x$
in $G-Z$. In (1) a trace of size $l\ge2$ has ratio at least
$q(l-1)/l\ge b$. Thus $u_x(Z)=\min(b,a_x(Z))$ is integral.
At maximum order (2) now gives the exact charge
$$
               \sum_{x\in J}\min(b,a_x(Z))\le |Z| .               \tag{7}
$$
No preliminary deletion, rounding loss or common deficit term
is needed. In particular at least $m-|Z|$ labels still occur
in intrinsic $C$-sets. This holds more generally if every safe
set with $l\ge2$ labels has deficit at least $bl$ and each
singleton deficit is zero.

There is a simultaneous consequence on **actual maxima of $G$**.
For every label $x$ and every maximum through it, prescribe
any nonempty menu of points in that maximum outside $J$.
One can choose one such maximum per label and one point from its
menu, with all chosen points distinct. In fact a set $Z$ covering
the menus of a subfamily of labels prevents any intrinsic maximum
through those labels in $G-Z$, since restoration preserves safety.
Apply (7) and Hall to the unions of the menus per label.

For example prescribe a competitor $y(x)\ne x$ in $J$ and,
on each maximum through $x$, select any one actual blocker of
$y(x)$ and any one of its points as the menu. A blocker exists
since no maximum contains both labels. Even these adversarial
projections admit distinct representatives. This conclusion
preserves true maxima but only pays one projected point. Section 4
pays for whole blockers with a deficit allowance.

## 6. Scale and a sharp distinction from the unconditioned test

At the packet scales $qm=\Theta(C)$, $q\to\infty$, take $b=q/2$
and $K\le\epsilon qm$. Then $|D|\le\epsilon qm+m$ and
$|L|\ge (1-8\epsilon-o(1))m$. For $p=o(qm)$ one may take
$h\to\infty$ slowly enough that $hp=o(qm)$. Equation (4) then allows
only $o(C)$ restored regions and $o(C)$ deficit. With a common
veto of size $o(m/R)$ the conditional optimality conclusion
holds for all but $o(m)$ members of $L$. For the weaker premise
$p\le\sigma qm$ at a fixed positive fraction, use (4) directly.
The vanishing fraction requires the stronger premise.
The packing gives $\Omega(qm)$ disjoint actual blocker points
when $\epsilon$ is small and (6) can be met. For example for
$p=o(qm)$ one needs only $o(m)$ alternative competitors per
demand, and for $p=q$ a specified singleton suffices.

Here is a control on which conditioning makes a funded difference.
Take $m\ge2$ independent labels, $q\ge4$, no regions, and
two independent points adjacent to every label and to a common
point $y$. Give each label $q+1$ disjoint four-vertex paths,
joining their first ends to that label and their last ends to
all other labels. There are no other edges. Put $b=q/2$.
With no labels the cap is $C=2+2m(q+1)$. With exactly one
label the same size is attained using $y$. With $l\ge2$ labels
the deficit is $ql+1$, since both ends are forbidden on precisely
their path groups. Thus $p=q$ and each label occurs in a maximum.

Deleting $y$ costs one and leaves the unconditioned rank unchanged.
But every singleton now costs a unit of deficit, and larger
nonempty traces have deficit $ql+2$. Hence all $u_x(\{y\})=1$,
and (2) gains $m-1$ at unchanged cap. This graph is below
first-failure order. It exhibits an actual conversion even when
testing the rank change at this deletion gives zero.

The unresolved issue is forcing a positive (2), or a different
funded operation from the conditional optima, in a maximum-order
failure. Near-order alone is not used to assert this. The
argument is a paper proof with [finite checks](conditional_plateau.py).
