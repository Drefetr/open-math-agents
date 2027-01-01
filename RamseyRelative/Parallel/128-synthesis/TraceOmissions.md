# Unlimited omissions paid by actual traces

The tests in [FirstStepRows](FirstStepRows.md) can cover a
dispersed family of cuts without any size bound on an omission.
The price comes from partial selections of sites. For two paths
and an independent first link, only original maxima matter.
Failure then needs at least $a^{a-1}$ distinct traces even if
there are arbitrarily many private stars. For general links
and path counts we give a weighted formula including near-maxima.

Section 4 realizes **every uniform hypergraph** as the colouring
problem for this construction, with genuine maxima on both sides.
One extra exterior list gives an order gain throughout the family.

## 1. A test at every deficit

Use a four-clique-free graph $G$ of safe cap $c$ with independent
union of nonempty twin groups $A,B$ of orders $a,b$ and links
$L,R$. Safe sets avoid bare edges and triangles. Set $d$ equal to
$c$ minus the largest safe size through both groups. Assume
$d>0$ or $L\cap R=\varnothing$. Fix a permitted projection $F$
from [FirstStepRows §1](FirstStepRows.md) and write
$$
 J(X)=(L-X)\cup\{y\in R:N_F(y)\subseteq X\}.
$$
Here the two roles of common neighbours are separate. The
projection puts a crossing pair in every shore assignment of a
forbidden clique, and of every edge incident to a bare neighbour
assigned to its own shore. Thus $J(X)$ is safe and retained bare
neighbours on their respective shores are isolated in the row.

Delete $A$ and install $a+1$ independent sites, including one
full row $L$ with $B$ adjoined if $d=0$. Use $n\le a$ tests
$J(X_i)$, filling any vacancies with $L$. Optionally extend
every test by the same safe list $Z$ outside $A,B,L,R$
anticomplete to $L\cup R$. Leave the full rows unchanged.

For an originally safe $S$ outside $A$ let $D(S)$ consist of
all bare neighbour singletons and link edges of $A$ contained
in $S$. Say $S$ passes $Z$ if it misses the isolates of $G[Z]$
and contains no edge of $G[Z]$. The empty list is allowed.
Require, only for $S$ passing $Z$ with $D(S)\ne\varnothing$,
$$
 \#\{i:X_i\text{ hits every member of }D(S)\}\le c-|S|.       \tag{1}
$$
It suffices to count only tests for which $S$ also misses
the isolates and contains no edge of $G[J(X_i)]$.

**Dichotomy.** Under (1) the installation gains one vertex
at unchanged cap or there is one original safe $c$-set $T$
through $A$ missing $B$, passing $Z$ (when $n>0$), such that
every blocker of $B$ in $T$ has, for each test $i$, a member
with a first neighbour in $F$ outside $X_i$.

Indeed rows are safe, so no original bare edge gains support
and no four-clique appears. The old part $S$ of an output safe
selection is originally safe. If $D(S)$ is nonempty no full row
can occur, and every selected test must pass the checks counted
in (1). Otherwise $S\cup A$ is safe. Excess now requires all
sites and $T=S\cup A$ of size $c$. This maximum misses $B$ by
the designated full row or by positive $d$ and twin closure.
A blocker of $B$ entirely retained in a test would preclude
that site. This proves the assertion, including for marked links.

## 2. Covering cuts by colours

Fix $1\le k<b+d$. Request $k+1$ disjoint paths in the
three layers of first steps $L$, last steps $R\cap T$ and
blockers of $B$ in $T$, using projection edges then membership.
Disjointness is within each layer. We may use $H=L$ or the
smaller universe from [FirstStepRows §4](FirstStepRows.md)
$$
 H=\{x\in L:|\{y\in R:x\in N_F(y),\ |N_F(y)|\le k\}|
                  \ge\lceil(b+d)/k\rceil\}.
$$
If every subset of $H$ of size at most $k$ is contained in
some $X_i$, the witness in §1 supplies the paths. Indeed a cut
of size at most $k$ using $u$ first steps is tested by an
omission containing all its first steps in $H$. Outside the
last steps and blockers of the cut, all remaining blockers
can be hit by endpoints charged to low-load first steps of
the cut outside that omission. This would hit all blockers
using at most $k-u$ points plus strictly fewer than
$u(b+d)/k$ for $u>0$, or just $k$ for $u=0$. But inserting
$B$ costs at least $b+d$ points.

Colour $H$ independently and uniformly with $g\ge k$ colours,
using $n=\binom gk\le a$ tests, one omission for each union
of $k$ colours. These always cover the required sets. Put
$$
 p=k/g,\qquad \lambda_j=n-\binom{g-j}{k},\qquad
 \rho_j=1-(1-p)^j,
$$
using zero for the binomial when fewer than $k$ colours remain.
Take $j=1$ for independent $L$ and $j=2$ otherwise.
For each eligible $S$ in (1) record only the family
$D_H(S)=\{E\cap H:E\in D(S)\}$. Ignore families containing
the empty edge. Keep each distinct family $D$ just once,
at the smallest deficit $e_D=c-|S|$ realizing it. Write
$\tau(D)$ for its transversal number. Then
$$
 \boxed{\quad\sum_{D:\ e_D<\lambda_j}
       \frac{n}{e_D+1}\rho_j^{\tau(D)}<1\quad}                    \tag{2}
$$
suffices for a gain or the requested paths inside one maximum.
One may substitute $\max(1,a-e_D)$ for $\tau(D)$ since dropping
a transversal allows inserting all $a$ twins.

**Proof.** Any one blocker meets at most $\lambda_j$ tests.
For a fixed test, membership of distinct points is independent
with probability $p$. A random such subset covers a family
of rank at most $j$ with probability at most
$\rho_j^{\tau(D)}$. Expose one edge in order up to its first
included point. Success here has probability at most $\rho_j$.
Remove edges hit by that point and erase the exposed absent
points from remaining edges. Any residual cover together with
the one point covers the original, so the residual transversal
number is at least $\tau(D)-1$. An empty edge kills the branch.
Induction on the number of edges proves the estimate. Markov's
inequality bounds the chance of more than $e_D$ covering tests
by the summand. A union bound proves (2). The tests themselves
need no independence.

For fixed $k$ and large $a$ take $g$ maximal. Then
$g=\Theta_k(a^{1/k})$, $\lambda_j=O_k(a^{1-1/k})$ and
$\rho_j=O_k(a^{-1/k})$. At order $L(c)$, failure of the path
conclusion requires at least
$\exp((1/k-o(1))a\log a)$ distinct surviving families at
those small deficits. This holds separately for every allowed
$Z$. There is no claim that so many families are impossible.

## 3. Two paths

Take $k=1,g=a\ge2$. With independent $L$ only maxima matter.
The sets $S\cap L$ contained in $H$ from eligible maxima must
admit a colouring with no monochromatic edge for (1) to hold.
This is also sufficient for (1), since the tests partition $H$.
Every edge has size at least $a$. Thus at maximum order in the
absence of two paths at least $a^{a-1}$ distinct such edges
are needed. With marked links only deficits zero and one
matter. For counts $N_0,N_1$ of retained families a sufficient
test is
$$
 aN_0(2/a-1/a^2)^a+
 \tfrac a2 N_1(2/a-1/a^2)^{a-1}<1 .
$$
The counts are of blocker families, not of exterior completions.

## 4. Arbitrary traces at dispersed stars

Let $\mathcal E$ be any nonempty $a$-uniform hypergraph on
$h$ points with $a\ge2$. Use $A$ of size $a$ complete to
$L=\{x_i\}_{i=1}^h$, with a leaf $z_i$ at each $x_i$ before
the attachments below. Use two disjoint copies of this device:

* For $s$ indices and width $w$, take independent groups
  $U_i,V_i,P_i$ of size $w$. Match $U_i$ to $V_i$, join
  $P_i$ completely to $V_i$ and to all $U_j$ with $j\ne i$.
* Its independence number is $sw+w$. Using no selector
  $P_i$ gives at most $sw$. Using two or more excludes all
  $U$ and loses a whole $V$ group per used selector, again
  giving at most $sw$. Equality at $sw+w$ requires exactly
  one full selector $P_i$, all $U_i$ and all other $V_j$.

The first copy uses $s=h,w=q\ge2$. Join each $x_i$ to
$U_i$ and put $B$ of size $q$ complete to $R=\bigcup U_i$.
The second copy uses $s=|\mathcal E|,w=t>a$ and indices
$E\in\mathcal E$. Join its selectors $P'_E$ to all $z_i$
with $i\in E$. There are no other edges. This is triangle-free.

The first device with $B$ contributes at most $hq+q$, since
taking $B$ excludes all $U$. The second with $A,x,z$
contributes at most $st+t+h$ with $s=|\mathcal E|$. Without
a unique active selector it gives at most $st+h+a$.
With one, taking $A$ loses at least the $a$ leaves of $E$,
and without $A$ the pendant matching suffices. The bounds
are attained together, even with both classes present, so
$$
                  c=hq+q+st+t+h,\qquad d=0 .
$$
Every maximum through $A$ missing $B$ chooses one whole $U_i$,
so its $q$ endpoints all use just $x_i$. Every $i$ occurs.
The projection is forced and $H=L$. Every maximum missing
$A$ contains all $x_i$ of some $E$, and each exact trace $E$
occurs with $B$ by taking the other leaves and all first
$V$ groups.

Hence a partition into $a$ tests succeeds **exactly** for a
proper weak $a$-colouring of $\mathcal E$. If $E$ is
monochromatic its exact maximum with $B$ takes that test
alone and exceeds the cap. Conversely §3 applies. Even for
arbitrary overlapping omissions on the same $a$ tests, an
uncovered $x_i$ lets the corresponding maximum through $A$
missing $B$ replace $A$ by all sites. Thus the omissions must
cover $L$ and each must avoid containing an edge, which implies
a colouring by choosing any covering index per point.

For $h>a(a-1)$ even a colourable instance needs omissions
beyond the disjoint size budget of FirstStepRows. The complete
uniform family defeats all these $a$ tests when $h>a(a-1)$.
Yet $Z=\bigcup_E P'_E$ is independent and anticomplete to
both links and hits every maximum. In fact just adding one
vertex adjacent to $L\cup Z$ gains order. A maximum missing
$A$ hits $L$ and every other maximum hits $Z$. The row is
independent. Thus this obstruction cannot itself be extremal.

[Checks](trace_omissions.py) exercise the probability estimate,
physical installations and the device calculation. The open
question is whether maximum order forces an effective exterior
list or a gain from the many surviving traces.
