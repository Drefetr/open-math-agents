# Packing whole witnesses for one chain of retained contacts

The slack in [CriticalPayments](CriticalPayments.md) can be spent
on an additive number of pivots. This gives a different conclusion.
One chain of physical contact sets works for a packing of **whole
disjoint safe selections**. On each selection one matching pays
every earlier deadline, includes a prescribed last point and
leaves only $C-t$ exterior points unmatched.
A common deletion can be chosen before the packing.

At a least failure, for a safe pool of size $t=\Theta(C)$,
one can take $\Omega(C/\log C)$ disjoint selections, each with
$\Omega(C)$ distinct payments to different pivots. Their deficits
can be bounded by any fixed positive fraction of $t$. In each
selection all paying pivots simultaneously pass the same weakened
test. We give the precise order alternative, including the price
of passing to that test.

## 1. Retaining physical contacts

Let $G$ be four-clique-free of order $n>M(C)$ at the least failing
safe cap $C$. Write $M(j)$ for triangle-free Ramsey order at
independence at most $j$. Freeze the bare edges and triangles of
$G$ as forbidden sets. Let $I$ be any originally safe set of $t$
pivots and $V=V(G)-I$. For every original forbidden set meeting both
sides, assign its exterior part as a blocker to one of its
pivots, chosen arbitrarily and fixed throughout. This includes
a singleton assigned to one end of each two-pivot triangle.
No forbidden set lies inside the pool. For a retained region $D\subseteq V$ put
$$
 A_D(S)=\{i\in I:\text{no blocker assigned to }i\text{ lies in }S\cap D\},
 \qquad d(S)=C-|S|
$$
for originally safe $S\subseteq V$. Thus a bare contact counts
only in $D$, and a two-point blocker only with **both** points in
$D$. We have $|A_V(S)|\le d(S)$ by joint insertion.

Start with $D_0=V$, $Y_0=\varnothing$. For $f=1,\ldots,e<t$
choose $D_f\subseteq D_{f-1}$ and $Y_f\supseteq Y_{f-1}$ minimizing
$$
                 |D_f|+\lambda |Y_f|,\qquad \lambda>1,
$$
subject to $D_f\cap Y_f=\varnothing$, $Y_f\subseteq V$ and
$$
         |A_{D_f}(S)|\le d(S)+f
           \quad\text{for every safe }S\subseteq V-Y_f.            \tag{1}
$$
The previous choice is feasible, so these objectives decrease
weakly and $|Y_f|\le |V|/\lambda$. No algorithm for finding the
minima efficiently is assumed. Write $D=D_e,\ Y=Y_e$, with $e\ge1$.

**Return or large retained region.** Put $a=t-e$.
For any intrinsic safe selection in $G[V-(Y\cup D)]$ all pivots
answer, hence its size is at most $C-a$. Indeed passing to an
induced subgraph can only create additional bare constraints on
surviving edges. Smaller-cap comparison gives
$$
     |D|\ge n-M(C-a)-t-|Y|
           \ge M(a)-t-|V|/\lambda.                                \tag{2}
$$
The second bound uses disjoint union. A violation of the first
gives a smaller counterexample directly. For $t=\Theta(C)$ and
$e=\lfloor(1-\epsilon)t\rfloor$, fixed $0<\epsilon<1$, take for example
$\lambda=2n/(n-M(C-a))$. This is bounded since $n>M(C)$ and
$M(a)=\Theta(M(C))$ by [Ramsey growth](RankLoss.md). Thus
$|D|=\Omega(n)$ without any upper estimate on four-clique-free
order. Increasing $\lambda$ allows a smaller common deletion.

## 2. One withdrawal and many simultaneous witnesses

Order **any** nonempty $U\subseteq D$ arbitrarily. The following
holds even with a further forbidden region $Z\subseteq V-Y$.
There are pairwise disjoint safe $S\subseteq V-(Y\cup Z)$ of
total size at least
$$
                       |U|/\lambda-|Z|.                            \tag{3}
$$
For each there is a prefix ending at $x\in U\cap S$. Write $P$
for this prefix without $x$, $R=D-P$, and $d=d(S)$. Then
$$
 |A_R(S)|\le d+e,\qquad
 |A_{R-x}(S)|= d+e+1,\qquad d\le t-e-1.                      \tag{4}
$$
In particular all the enlarged answer sets work at the **common**
region $D-U$. Each selection permits the simultaneous return of
these pivots to $S\cap(D-U)$. The finer prefix can vary.

To prove this, add all previous selections to $Z$ temporarily,
calling the union $Z'$. While $\lambda|Z'|<|U|$, (1) must fail
at $D-U$ outside $Y\cup Z'$. Otherwise retaining
$D-(U\cup Z')$ and deleting $Y\cup Z'$ improves the last
objective, with all earlier sets unchanged. Find the first
prefix causing any failure there and take one offending $S$.
The previous prefix satisfies (1) on **all** selections still
under consideration, including every subset of $S$. The point
$x$ must belong to $S$. The new answers on $S$ equal the old
ones on $S-x$, so the new count is at most $d+1+e$. It exceeds $d+e$,
and hence equals $d+1+e$. The old count on $S$ might be
smaller than $d+e$ if several pivots are released together.
Choose any newly released pivot $i$. Add $S$ to the packing.
The failing points occur in strictly increasing order since
all remaining selections now avoid $x$. This proves (3).

## 3. Deadlines on the same matching

Use $B=A_{R-x}(S)$ of size $d+e+1$. Match $e+1$ different
pivots of $B$ to different points of $S$, each along an original
blocker contained in $S$ lost in the chain or prefix. We may
require $x$ as a matched point and, simultaneously, for every $0\le f\le e$,
**at most $f$ matched points outside $D_f$**. All matched points
are outside $D-U$.

For each pivot in $B$ project each of its original blockers in
$S$ onto the point at which it was first lost, breaking ties
arbitrarily in each layer $D_{f-1}-D_f$. For a blocker first
lost during the prefix use the point then being withdrawn.
In particular every blocker of $i$ still present in $R$ projects to $x$. Every
projection lies outside $R-x$. A blocker wholly in $D_f$
projects inside $D_f$.

For $J\subseteq B$ remove from $S$ the set of all projected
neighbours of $J$ in $D_f$. All of $J$ now answer at level $f$.
By (1) these neighbours number at least $|J|-d-f$. Hence the
projection graph restricted to $D_f$ has a matching of size
at least $e+1-f$, by Hall with $d+f$ common dummies.

Start at $D_e$ with the pair $i,x$. Pass to the successively
larger $D_f$, augmenting until the next quota is reached.
Alternating augmentation preserves previously covered points,
including $x$, but may change their mates. Thus **$x$ is
prescribed as a point**. The matched pivot there need not be
$i$ chosen to start the augmentation.

**Complete the other side without competition.** Every pivot
outside $B$ can simultaneously be matched to a different point
of $S\cap(R-x)$. Project each of its blockers wholly there to
either endpoint available in the blocker. On $S-x$ the preceding
prefix $R$ has exactly $d+1+e$ answers, saturating (1) with
$D_e$ replaced by $R$. Removing the projected neighbours of
any group of the other pivots frees that group while keeping
all these answers. The preceding prefix was feasible on every
such subset. Hence at least the group size was removed, proving
Hall. These points are disjoint from the first matching.

Thus **one matching covers $t-d$ pivots and leaves just $C-t$
points of $S$ unused**. Exactly $e+1$ payments lie outside
$R-x$, and at most $f$ lie outside each $D_f$. In particular
$$
  e+1\le |S-(R-x)|\le e+1+C-t,\qquad
                |S-D_f|\le f+C-t.
$$
The insertion $(S\cap(R-x))\cup B$ therefore has deficit at
most $C-t$. Its exact deficit counts only unmatched points
outside $R-x$. For $t=C$ it is a maximum.

**Synchronize the prefixes.** For each packed selection write
$R_S,x_S,B_S$ for its data. Withdraw just
$$
       H=\bigcup_S S\cap(D-(R_S-x_S))\subseteq U .
$$
Disjointness gives $S\cap(D-H)=S\cap(R_S-x_S)$ for every
selection. Thus $A_{D-H}(S)=B_S$ simultaneously, and each
return keeps the exact deficit above. The cost is at most
$(e+1+C-t)$ per selection and includes every prescribed point.
Deleting $Y\cup(V-D)\cup H$ physically from the exterior realizes
all these restrictions. Safety of the insertions is measured
in the original graph, where the returns are being made.

To see what remains, put $T_S=S\cap(D-H)$.
For any collection of selections, choose a common subset of
their returning pivots and test it against the union of the
$T_S$. Singletons cannot block it. The only additional pivot
blockers are triangles using points of two different $T_S$.
Thus the simultaneous construction exposes precisely the
cross-selection tests still required, including original
forbidden cliques in the exterior union itself.

## 4. Scope

Taking $U$ of order $\Omega(n)$ in (2) with the stated parameters
and $Z=\varnothing$ gives $\Omega(n/C)$ whole selections by (3).
The first matching has size $e+1$, and $d<\epsilon t$ by (4). For each selection even
the lost parts of the blockers of $B$ have transversal number
at least $e+1$, by removing a transversal and returning $B$.
A maximal disjoint family of lost parts therefore has size at
least $(e+1)/2$. Their retained partners may coincide. A matching
of points need not supply disjoint whole triangles.

**Degeneracy at a maximum pool.** At $t=C$ condition (1)
is equivalent to frozen safe rank at most $f$ on
$V-(D_f\cup Y_f)$. Necessity follows by testing sets there,
and sufficiency by returning the answers to $S\cap D_f$.
Consequently failure can always be witnessed by just $e+1$
lost points in that case. The returned maximum may be $I$
itself. This is a real limitation of additive slack. For
$t<C$ the same rank condition suffices but the test on the
complement alone only gives rank at most $f+C-t$.

**Deletion can be strictly cheaper.** Take a complete bipartite
graph with two shores of size $b\ge2$, give every vertex its
own pendant pivot, and add one isolated vertex. The cap is
$2b+1$ by the pendant matching and the pivots plus the isolate.
At $f=b-1$ the isolate together with either whole shore forces
one retained point per shore in the absence of deletions.
Those two points suffice. Deleting the isolate allows empty
retention, strictly cheaper for $1<\lambda<2$. This compares
the two choices at that level with all contacts initially
available (for $b=2$ it is the first step). The control has
linear order and makes no first-failure claim.

The common withdrawal does not ensure safety across selections
or pay for all the vertices removed in a graph replacement.
The general comparison remains open.

[Checks](contact_deadlines.py) test the finite assertions.
