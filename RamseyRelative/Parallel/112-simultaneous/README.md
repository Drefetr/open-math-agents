# 112 · Simultaneous conflicts at the bare crossing

[Density](Density.md) concentrates the conflicts on a basis of triangle incidence columns, forces twelve aggregate excess incidences and ties the rank-two case to individual compulsory selections.

[Parity](Parity.md) gives a common-cover criterion beyond single-centre erasure and forces ten excess triangle incidences in a surviving private obstruction.

[Upper](Upper.md) gives an unbounded local obstruction to the common one-point cover on the original exterior and a sufficient condition after erasing marked spokes. The global first-failure implication remains open.

[Supplement](Supplement.md) rules out a joint one-point cover for the hub and one private quartet after guarding the two path interiors. It also gives a clique constraint for several private labels.

**Paper result.** A deficit of $d$ in the joint conflict cover after guarding
a common-neighbour set forces a matching of size $d$ from that set to
tips of $wt$ seeing both arms of the site restrictions. Here $t$ ranges
only over the private candidates in the deficit. The matching is in
the original graph. In particular a single private candidate and the
hub cannot rely on one common blocker after the indicated deletions
unless the extra incidence in §3 exists. I do not prove unconditional
exclusion.

## 1. Domain and actual conflicts

Use [Bare §§1–2](../../JointRepair/Bare.md) in the mixed five-tip
case of [MixedRows](../../JointRepair/MixedRows.md). Assume the six safe
roots in order $x,u,y,v,w,l$ around $a$, the ambient minimum rows of
costs $10,9,9$ with union 20, and the exceptional bare $up$ with
$p\in T_{vw}$. Thus $X_i$ consists of $u,x,y,l,p,a$ and the four
remaining tips of $ux$. Each nine row consists of its ends, the two
crossing partners, $a$ and four private tips. Fix these rows throughout.
Use $D=V\setminus(X_j\cup X_k)$, $H=D\cap T_{vw}$,
$T=D\cap T_{ux}$, **$J=H\cap T=\varnothing$**, $Q=T$,
$R=D\setminus(Q\cup\{p\})$, $A=R\cap T_{uy}$, $B=R\cap T_{xl}$,
$W=R\setminus(A\cup B\cup H)$. Thus $|D|=n-15$, $|R|=n-20$.
Assume $K_4$ freedom, $S(G)\le C$ and global minimum marks at
$n=M(C)+1$ under this cap. No gap is used below. In the first-failure
application with $\Delta_3\ge13$, [Reopening §2](../../JointRepair/Reopening.md)
gives both unit costs and by signing gives nonempty sets

* $L$ of private $wl$ tips seeing $v$,
* $Y$ of private $yv$ tips seeing $w$.

Both sets together are independent as tips of $vw$, and miss $a$
by clique exclusion on their respective paid edges. They miss $H$
as well. Write $I=\{a\}\cup L\cup Y$.

For any safe quartet take as singleton conflicts all bare neighbours
in $D$ of its members and all tips in $D$ of its edges. Take as pair
conflicts all edges of its links on $D$ having a common neighbour in
$D$. Spoke marks are ambient. Discard conflicts meeting $A\cup Q$,
which the forced lists already exclude. On this domain the resulting
families $\mathcal C_i$ are as follows. In each row include the bare
contacts and supported link edges of $i$ itself, plus the indicated
singletons.

| $i$ | quartet | additional singletons restricted to $D\setminus(A\cup Q)$ |
|---|---|---|
| $a$ | $x,y,w,a$ | $T_{ax},T_{ay},T_{aw}$ |
| $t\in L$ | $x,y,v,t$ | none |
| $s\in Y$ | $x,y,w,s$ | $T_{ys}$ |

Indeed $x$ has independent marked contacts outside $X_i$ (here
$X_i$ denotes the ten row), and misses $p$. Both kinds of private
labels are outside that row. The paid pairs return separately on
$D$, and $xv$ has no tip outside the two corresponding rows by
reciprocity. For $t$, apply the $yv$ row also to $t$ outside it.
For $s$, apply the $wl$ row also to $s$ outside it. The edge $ys$
is marked by $v$ but its tips must be tested separately. Neither
private label can complete a root triangle in its listed quartet
($xy,xw,yw$ are absent and $t$ cannot witness $xv$). These facts
also check safety on the empty exterior. Literal reflection gives
$u,l,w,s$. Off $A,Q$ its conflicts are the bare contacts and
supported link edges of $s$, plus the singleton $p$ from $up$.
Indeed $u,s$ lie outside the $wl$ row and $s$ lies outside the
ten row. The $wl$ row handles $u,s$ individually and rules out
a triangle with both and either paid end by independence of the
paid links. At $u$ the contacts off $Q,p$ including $s$ are
independent with marked spokes, and $p$ is isolated in this link.
Thus the reflected quartet cannot pay the violating selection
below. Keeping $x,y$ avoids this problem.

For the common base $x,y,w$, enlarge only $\mathcal C_t$ by
singletons
$$
 P_t=W\cap T_{wt},\qquad t\in L.
$$
Call the resulting families $\mathcal D_i$. Indeed $wt$ is marked
via $v$, and its surviving tips miss $H$ by tip independence at
$vw$, and miss $B$ since $w$ misses $B$ by the $wl$ row.
Thus these are all extra conflicts. No triangle involves two labels
of $I$. Hub conflicts lie in $W$ by clique exclusion, and every
$t$ conflict meets $W$ since its contacts in $B$ are marked via
$l$ and $B$ is independent. We make no such assumption about $s$.

## 2. One selection and a joint cover bound

For **every** legal extension of the four group rows in
[Guard §1](../../JointRepair/Guard.md) put
$K=U_6\cup(U_0\cap U_3)\cup(U_{12}\cap U_{14})$.
There exists **one** intrinsically safe $E$ in $D$ of size $C-3$
missing $K$, containing $p$, hitting $B$ and $H\setminus\{p\}$.
Every selected $B,H$ pair has a common neighbour in $D$ provided no unsupported missing $B,H$ pair shares a site row. All extensions used in §§3–4 satisfy this proviso.
For a family $\mathcal F$, write $\mathcal F[E]$ for conflicts
contained in $E$ and $\tau$ for minimum vertex cover size, counting
a singleton as compulsory. On this same $E$,

$$
 \tau\left(\bigcup_{i\in F}\mathcal D_i[E]\right)\ge |F|
 \quad(F\subseteq I),\qquad
 \tau\left(\bigcup_{t\in F}\mathcal C_t[E]\right)\ge |F|
 \quad(F\subseteq L).
$$

Every $\mathcal C_i[E]$ is nonempty. In particular, if $K$ includes
all $P_t$ then the first inequality uses the original quartet
conflicts throughout. This is always a legal option by putting their
independent union at 0 and 3. Hall's condition then gives distinct
representatives from the incident points of the respective conflict
families, even if the same supported pair obstructs several labels
(the cover bound itself is stronger).

**Proof.** First complete unsupported missing $B,H$ pairs as in
[Bare §5](../../JointRepair/Bare.md), with the following qualification
for arbitrary extended rows. Skip a pair if both ends occur in one
site row. For the full common-neighbour conclusion we require that
no such unsupported missing pair shares a row. All constructions
below meet this condition. Without it the conclusion applies only to
unskipped pairs. Independence of the two classes precludes triangles
with multiple added edges, and the common-neighbour test precludes
one new edge in a triangle. The sites create no triangles. Thus marks
are exactly the intrinsic marks of the original $D$, with $yv$ lost,
and order is unchanged. A violation must exist by minimality.

The ordinary payment and four exceptional lists of Guard §1 give
four selected sites and a remainder missing $K$ (hence $A,Q$).
Indeed when ordinary payment works the violation is impossible.
The three roots $y,l,v$ return, giving equality $|E|=C-3$.
If $B$ is missed add $x$, if $p$ is absent add $u$, and if only
$p$ hits $H$ discard it and return $y,l,v,w,u$. These are the
returns of Bare §2. Added bare edges cannot be selected, so $E$
is intrinsically safe before completion and has the asserted support
property.

Delete from $E$ any cover of the first union. The remainder returns
$x,y,w$ and **all** of $F$ by §1. A pair in the remainder that is
an edge has support in the original $D$, exactly the domain used
in the test. Thus $C-3-\tau+3+|F|\le C$. Use $x,y,v$ instead for
the second bound. Taking individual quartets proves nonemptiness.
This proof uses partial covers and permits a fresh choice of rows
for every application. $\square$

## 3. Matching forced by a joint deficit

Fix any $F\subseteq I$, in particular $F=\{a,t\}$ or the hub
and every private candidate. Write $P=\bigcup_{t\in F\cap L}P_t$.
Choose disjoint independent sets $S,Z,U\subseteq W$ with
$S$ missing $N(A)$ and $U$ missing $N(Q)$. These are additions
at 6, at both 0 and 3, and at both 12 and 14 respectively.
They are legal by the masks in Guard §1. Define

$$
 D'=D\setminus(A\cup Q\cup S\cup Z\cup U).
$$

Take **any** cover $B_*$ of $\bigcup_{i\in F}\mathcal C_i[D']$
inside $D'$. If $d=|F|-|B_*|>0$, there must be a matching of
size at least $d$ between $Z$ and

$$
 P_*=(P\cap D'\setminus B_*)\cap N(A\cup S)\cap N(Q\cup U).
$$

Moreover for the full $Z$ at least $d$ distinct points of
$P_*\cap N(Z)$ occur together on a selection of §2. In particular
if the hub and one private quartet have all surviving conflicts
hit by the same point, this forces an edge even when each quartet
separately still has an obstruction. A smaller matching suffices
to contradict minimality by a same-order repair.

**Proof.** Put only $Z'\subseteq Z$ at 0 and 3 initially. Of
$P\cap D'\setminus B_*$ put every point missing $N(A\cup S)$
at 6, then all remaining points missing $N(Q\cup U)$ at 12 and
14, then all remaining points missing $N(Z')$ at 0 and 3.
All these points belong to the independent set $D\cap N(w)$.
The new classes remain disjoint and legal. Apply §2 to these rows.
Deleting $B_*$ and $Z\setminus Z'$ from the selection covers
all true conflicts. The only extra conflicts for the common base
are singletons in $P_*\cap N(Z')$ after those deletions. Therefore

$$
 d\le |Z\setminus Z'|+|E\cap P_*\cap N(Z')|.
$$

This proves the simultaneous assertion at $Z'=Z$. Dropping $E$
gives the deficiency form of Hall's theorem, or simply observe that
every bipartite vertex cover with left part $Z\setminus Z'$ must
contain the indicated neighbourhood on the right and apply König's
theorem. The selections for different subsets need not agree.
$\square$

One can use a smaller cover if it works only on feasible selections.
Precisely, it suffices that $B_*$ hit each true conflict contained
in $D'$ that occurs in **any** intrinsic $(C-3)$-set missing $A,Q$,
containing $p$, hitting $B,H\setminus\{p\}$ and satisfying the
common-neighbour condition of §2. This follows by the very same
deletion proof. No test requires colouring harmless points.

## 4. The same two labels on both paths

Suppose the paths of [Guard §2](../../JointRepair/Guard.md) are
$b_u,q_0,s_u,q_1$ and $b_x,q_0,s_x,q_1$, with $b_u\in A,b_x\in B$.
Here $q_1$ sees $y,l$, $q_0$ misses both by clique exclusion,
and each middle edge has a witness in $D$. The internal old contacts
$s_u,s_x$ are outside $A,B$ by the path edges, tip independence
and $R\cap T_{ux}=\varnothing$. If in $H$ they cannot participate
in the listed conflicts. In what follows retain only points in $W$.

**Shared witness $z$.** Put
$Z=W\cap N(q_0)\cap N(z)$ and $S=U=\varnothing$.
This independent set contains both retained internal contacts.
Every unit of joint deficit outside it needs a distinct edge
$f e$ with
$$
 f\in W\cap T_{q_0z},\quad e\in W\cap T_{wt}
 \cap N(A)\cap N(Q),\qquad t\in L\cap F.
$$
The $e$'s avoid the chosen cover and $Z$. For example if the only
points needed in $Z$ are the two internal contacts one may take
just those as $Z$. A deficit two then needs separate neighbours
for the two contacts. More generally one may drop any point of
$Z$ incident with no true conflict without increasing the cover
cost. If $e$ sees $q_0$ it must miss $z$ by clique exclusion on
$q_0z$. If $e$ sees $z$ it must use another of the four labels
for its $Q$ incidence.

**Separate witnesses $z_u,z_x$.** Take
$Z=W\cap T_{q_0z_x}$ and
$S=(W\cap T_{q_0z_u}\cap N(u))\setminus Z$, $U=\varnothing$.
The set $S$ misses $N(A)$ by independence of $N(u)\cap R$.
Both internal contacts are again removed if retained. Now the
matching must go from the $x$ witness set to $P$ points seeing
$Q$ and seeing $A$ or $S$. In particular take just $s_x$ for $Z$
and $s_u$ for $S$ when retained. A positive deficit requires a tip
of $wt$ seeing $s_x$, seeing $Q$, and seeing $A$ or $s_u$.
If the contacts are nonadjacent one can also use both at 0 and 3
and recover the stronger $N(A)$ requirement. These statements
do not assume independence across different witness sets.

## 5. Boundary and checks

The remaining problem even with shared witness is to exclude a
single first failure in which for every minimum-row choice and
every legal extension the simultaneous selections of §2 exist
(with the stated completion qualification), and for every $F,S,Z,U$
and cover in §3 the required matchings exist whenever the deficit
is positive. This includes the case of no positive deficit.
For the original independent-row quartet test itself the exact
failure quantifiers are that for each candidate and every legal
extension there is a singleton or supported pair of its table
disjoint from $K$. The stronger necessary conditions above do
not claim equivalence to that local failure. No unconditional
quartet or result for nonempty $J$ is claimed.

The proof uses [Guard.lean](../../JointRepair/Guard.lean) only
as a reference for the existing site alternatives and transfer.
The joint inequalities, completion and matching are paper proofs.
No new Lean compilation or computational exclusion is claimed.
The control is [GuardFamily §4](../../JointRepair/GuardFamily.md).
From the repository root run

~~~text
python -B RamseyRelative/JointRepair/guard.py
~~~

The shared-witness line at parameter 21 was

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
~~~

This is a local control, with the hub repair already successful.
Source branch research/rr-joint-repair was refreshed at
`6c673c32fa0c636a110600bbd9a2e112e86d5bea`.
The assigned branch was absent at initial lookup. A second lookup
still showed the pin. Later movement is independent of this base.
