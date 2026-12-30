# 116 · Removing the common witness without losing a vertex

Base **6c673c32fa0c636a110600bbd9a2e112e86d5bea** on research/rr-joint-repair.
The source refresh matched the pin. The assignment branch was absent.

**Result (paper).** In the linked [GuardFamily §4](../../JointRepair/GuardFamily.md)
for every $t\ge21$, erase just $zs_u$ in $G[D]$. Add two nonadjacent
vertices on $H$ and $F_u$ respectively. This has order $2t+46$ and
exact safe cap $t+27=C-3$. Erasing $zs_x$ instead and using $F_x$
works too. One edge is optimal among erasures for the fixed Guard return.
Below we give structural conditions for the same saving with a transversal
of witnesses, including an arm test requiring no search over signs.

## 1. What the edit must preserve

Use the exceptional bare five-tip hypotheses of
[Guard §2](../../JointRepair/Guard.md), including its root incidences.
In particular $D=V\setminus(X_j\cup X_k)$ has order $n-15$,
$H=D\cap T_{vw}$ includes $p$, $T=D\cap T_{ux}$ has size four,
$Q=T\setminus H$, $J=T\cap H$ and $R=D\setminus(T\cup\{p\})$.
For $r=u,x$ respectively take $c=y,l$. Write
$P=D\cap N(r)$, $L=G[P]$, $F=P\cap N(c)$ augmented by $p$ at $u$.
Thus $F$ is independent and includes all bare contacts of $r$ in $D$.
The shores of $L$ are $T$ and $P\setminus T$, with $p$ isolated if present.
This uses the full arm, without choosing enlargements of the crossing
sets $A,B$ of [Bare §2](../../JointRepair/Bare.md).

For **every** edge $ij$ of $L$ store
$$W_{ij}=D\cap N_G(i)\cap N_G(j).$$
These sets miss $P$ by clique exclusion. Consider first simultaneous
erasures $E$ of edges marked in $G[D]$, leaving $L$ intact. In
$K=G[D]-E$ the complete updated record is
$$ W'_{ij}=\{d\in W_{ij}: id,jd\notin E\}.$$
Write $M'$ for the link edges with nonempty updated record. Start $X=F$
and iterate $X\gets X\cup N_{M'}(N_L(X))$ to stability.
Failure means $X$ contains an edge. Equivalently some simple odd
$F$-to-$F$ path still has every even step in $M'$. Indeed concatenate
the two even derivations to an internal edge of $X$, reversing the
second. Repeats cut out even segments by bipartiteness. Conversely
the even prefixes force the penultimate point. This is the
[paths.py](../../JointRepair/paths.py) test. Orient paths from the
non-$T$ shore. The possible lengths are 3, 5 and 7. Thus a cut must
empty **all** witnesses of at least one even edge on **each** path.
Erasing a witness on an odd edge alone has no effect on this test.

**Projection lemma.** If $X$ is independent, take
$U=P\setminus N_L(X)$. One may further omit any points outside $X$
isolated in $M'$. Attach independent sites $h,b$ with rows $H,U$.
Require every triangle of $G[D]$ lost to $E$ to contain a retained
edge bare in the **final** graph. Then the cap is at most $C-3$.

Indeed both rows avoid triangles, so the graph is $K_4$-free.
No ambient bare edge in $D$ was erased or promoted, since $H$ is
independent and any edge inside $U$ had ambient witness $r$.
The lost-triangle condition therefore projects every exterior selection
to ambient safety. It is also necessary for this identity projection
with no sites selected, since otherwise the lost triple itself is safe.
An edge bare in $K$ inside $U$ gains a mark and cannot pay this charge.

Return $y,l,v$ always, $w$ for $h$, and $r$ for $b$.
As in Guard §2, the returned roots are safe, the base three have
no exterior conflicts, and adding $w$ only requires excluding $H$,
done by bare spokes. The extra root's bare contacts and crossing tips
are excluded by bare spokes to $F\subseteq X$. All spokes to $X$
are bare since its link neighbours were omitted. A selected link
edge with $b$ cannot be internal to $U$ by the site triangle.
Otherwise it needs support in $K$ since neither site supports it.
An omitted end incident to $M'$ belongs to $N_L(X)$, forcing the
other end into $X$, impossible. Thus for zero, either one, or both
sites the gains in old labels are respectively 3, 4, 4, 5. This proves
the lemma for $S(G)\le C$.

## 2. Single witness and bounded sets

**Single spoke.** Suppose $s\in P\setminus F$, $z\notin P$ in $D$,
and every obstructing path has an even edge $si$ with $W_{si}=\{z\}$.
If $D\cap N(s)\cap N(z)$ is nonempty and consists entirely of points
$i\in P$ with $W_{si}=\{z\}$, erase $zs$. The cut succeeds.
Every lost triangle $zsi$ has $si$ bare afterwards. All link edges at
$s$ unsupported after erasure suffice to omit $s$ from the row
(it cannot enter $X$). More generally when some remain supported,
check that $s$ or $i$ is omitted for each such blocker, or that another
edge of that triangle is finally bare. The cut hypothesis alone
does not certify projection.

**Simultaneous thinning at the arm contacts.** For each
$s\in P\setminus(T\cup F)$ inspect $K_s=G[D\cap N(s)]$.
Call $s$ eligible if every nontrivial component meeting $P$ is
bipartite with all its $P$ points on one shore (per component).
For each eligible $s$ keep that shore and erase the spokes from $s$
to the other shore in those components. Leave other components alone.
This works simultaneously for **all** eligible $s$.

Indeed the centres are independent. Every erased spoke was marked,
no link edge was erased, and each lost triangle contains just one
centre. Its retained centre spoke is bare since all possible witnesses
lay on the erased shore. Every link edge at an edited centre now has
empty record, including those originally unsupported. No other link
record changes since each erased edge has just one endpoint in $P$.
Omit all edited centres from $U$ as allowed in §1. Their bare spokes
stay bare, even to points outside $P$. This proves the claim by the
projection lemma whenever the new closure succeeds.

Consequently in a first failure at the budget of §4, **on each arm**
there must be a supported path whose every even step ends at a
non-$T$ contact with a touched odd cycle or two $P$ points at odd
distance in a bipartite component of its neighbourhood in $D$.
Here a touched cycle means one in a component meeting $P$.
Take a shortest surviving path, so no internal point is forced
(an odd subpath to an endpoint would suffice). Each even step ends
at an ineligible centre, proving the assertion. This also proves
completeness for the operation of fully thinning any subset of
eligible centres, by monotonicity of the support records.

In particular let $Z\subseteq D\setminus P$ have size at most $k$,
including $k=1$. Suppose every path has an even step $is$ with
$\varnothing\ne W_{is}\subseteq Z$ ending at an eligible centre.
Then the return is affordable, regardless of the number of paths.
For a version erasing **only** spokes to $Z$, require that at each
chosen centre the union of the opposite shores above is contained
in $Z$. A simple sufficient case is that all nontrivial components
meeting $P$ there are stars centred in $Z$ with leaves in $P$.

**Thinning directly at witnesses.** Alternatively, for independent
$Z$ take any bipartite components with edges in each $G[D\cap N(z)]$,
$z\in Z$, and erase spokes to one shore per chosen component.
The same independent-centre argument applies. Here $z\notin P$
automatically protects the retained bare spoke from the second site.
For a particular path edge $ij$, killing witness $z$ is equivalent
to choosing the component containing $ij$, independent of shore.
Thus choosing all bipartite components is strongest for this operation.
For one common sole witness it suffices that every path has such an
even step in a bipartite component of its link.

For arbitrary bounded $Z$, even with edges inside it, the following
finite test is exact for partial erasures incident to $Z$ with identity
projection and these fixed returns. Enumerate subsets of the marked
edges of $G[D]$ incident to $Z$, then all $U\subseteq P$. Skip a failed
closure. Require the final lost-triangle test, bare spokes to $F$,
and for each $ij\in M'$ either both ends copied or a bare site spoke
at one end. These conditions suffice by the proof in §1. They are
necessary by selecting the lost triple alone, $b$ with one forced
point, or $b$ with the supported pair respectively. Bare spokes to
$F$ propagate to $X$ by the same pair test, justifying the skip.
This is a specification, with no claim of polynomial running time.

## 3. The linked family

Write $s=s_u$ or $s_x$ and $I=A_1$ or $B_1$ respectively in
GuardFamily notation. The entire link record on each arm is

| Edge | Number | Witnesses in $D$ | After removing $zs$ |
|---|---:|---|---|
| $iq_0$, $i\in I$ | 5 | $\{z\}$ | $\{z\}$ |
| $sq_0$ | 1 | $\{z\}$ | empty |
| $sq_1$ | 1 | $\{z\}$ | empty |

Indeed the only contacts across the shores are the listed joins.
For $iq_0$ the block contacts miss $q_0$, the other arm's ordinary
neighbours of $i$ miss $q_0$, and the $A_1,H_0$ join was removed.
The extra neighbours of $s$ in $D$ are $B_0$ or $c_a,d_a$ besides
$z,q_0,q_1$, and miss both tips and $z$. Hence the full common
neighbour set of $z,s$ in $D$ is exactly $\{q_0,q_1\}$.

The nonisolated forced labels are $I$ and $q_1$. All five paths
are $i,q_0,s,q_1$, by the tree structure. In particular the
middle edge, unlike a single first edge, cuts them all. After erasure
$X=F$, $N_L(X)=\{q_0,s\}$ and $U=F$. The two lost triangles
are blocked by $sq_0,sq_1$, both finally bare. In particular $q_1$
is copied but $s$ is not. The $H$ row is unchanged. This is also
a star at the arm contact in §2. Without an edit the supported paths
forbid the fixed rule by the pair test, proving one-edge optimality.

For equality, take $E_1$ of GuardFamily §3 with the $e_a$ part omitted.
It avoids both tips $q_0,q_1$ and $z,s_u,s_x$. It loses no support
on a selected pair, so its $t+27$ labels are safe without either site.
The construction is local, with no assumption that this family is
a first failure.

## 4. Price of deleting a label

Under the least failing cap hypothesis use $n=M(C)+1$, $C\ge3$,
$\Delta_3(C)\ge13$ and smaller-cap order comparison as in
[Returns §§1–2](../111-synthesis/Returns.md). With $d$ deleted labels
and two sites the order at cap $C-3$ is
$$n-13-d=M(C-3)+\Delta_3(C)-12-d.$$
Thus $d\le\Delta_3(C)-13$ suffices. All erasures above have $d=0$.
No minimum-mark or equality induction is used.

At $|D|=M(C-3)-1$ outright deletion of $z$ leaves only $M(C-3)$
after both additions. Here is a separate exact repayment test.
After deleting $z\notin P$ recompute the records and closure on the
remaining graph, restrict $H$ as well, and suppose the return succeeds.
Call the resulting graph $B$, of cap at most $C-3$ by §1
(deletion loses no triangle on surviving labels). A third site
with independent row $I\subseteq V(B)$ works exactly when $I$ hits
every safe $(C-3)$-set of $B$. All new spokes are bare, no old status
changes, and the site can be added precisely to selections missing $I$.
This gives order $M(C-3)+1$ at cap at most $C-3$ when it works.
There is no automatic credit for the deleted witness.

**First remaining obstruction.** A sole witness on each critical step
may lie in a nonbipartite link component and the arm contacts may
also fail the parity test above. Partial erasures can leave lost
triangles with all surviving edges marked. It remains open here
whether a shared transversal alone always allows an affordable edit.
The residual path condition concerns the stated thinning operations
only.

## 5. Reproduction

From this directory run `python -B check116.py` with Python 3.10+
and assertions enabled. Output on Python 3.13.4 follows.

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
21 u edges 7 order 88 cap 48
21 x edges 7 order 88 cap 48
24 u edges 7 order 94 cap 51
24 x edges 7 order 94 cap 51
32 u edges 7 order 110 cap 59
32 x edges 7 order 110 cap 59
~~~

[check116.py](check116.py) reuses [guard.py](../../JointRepair/guard.py)
for construction, the old control and exact cap. It checks both
directions of every link record, clique exclusion and all four return
patterns. For each old forbidden pair or triple contained in the
exterior plus returned labels it tests the sites with exactly the
exterior part. Heredity makes this exhaustive for projection.
The cap solver groups independent twins, since one selected twin
permits all, and branches on deleting or keeping a whole class in
the bare-pair and triangle constraints. Keeping forces all pair
partners out and shortens remaining incident triples. This exhausts
both possibilities. Thirteen isolated array placeholders contribute
exactly thirteen to the raw optimum and are subtracted.
These finite checks illustrate the paper proofs. No conjecture is
used as a lemma and no Lean compilation is claimed.
