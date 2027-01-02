# Retaining prescribed points with a linear independent reserve

The reserve in [PrescribedMass](PrescribedMass.md) needed enough
surviving **order** for a Ramsey comparison. We can instead keep
a much smaller random graph with controlled average degree. Each
successful trial keeps many prescribed choices simultaneously and
produces a large independent set anticomplete to them.

Two consequences at Ramsey order are

* exact prescribed frequencies up to size
  $\Omega(C/(\log\log C)^{1/3})$,
* at a fixed positive fraction of $C$, a law retaining each point
  of any one prescribed safe group of order $O(C/\log\log C)$
  with probability $1/4$, and each pair with probability at least
  $1/32$. The other points come from a dispersed reserve.

The second statement gives a charge for common contacts on a cut.
The asymptotic proof uses the preprint independence estimate of
[Davies, Dhawan, Methuku, Nguyen and Seo, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
throughout. It remains conditional on that input.

## 1. A reserve with simultaneous activations

Fix $\eta>0$ and take $C$ sufficiently large. Work in any
four-clique-free graph $H$ of maximum degree at most $C$.
A safe set excludes triangles and edges on no triangle. Let $R$
be any reserve of size $N\ge\eta C^2/\log C$, and $S$ a disjoint
set of $m$ points, where
$$
                   m\le a C/\log\log C.                           \tag{1}
$$
There are positive constants $a,b$ depending only on $\eta$ such
that one can choose random $J\subseteq S$ and $I\subseteq R$
with

* $I$ independent, $|I|=\lfloor bC\rfloor$, and no edge from $J$
  to $I$,
* $\Pr(i\in J)=1/4$ and $\Pr(i,j\in J)\ge1/32$ for distinct
  $i,j\in S$.

There is no safety assumption on $S$ here. If it is safe in $H$,
so is the union. All the probabilities on $S$ can also be thinned
down individually, with the pair bound adjusted accordingly.

### Preparing the reserve

Set $K=\lfloor\log C/(64\log\log C)\rfloor$, $s=\lceil\log C\rceil$,
$B=64$. Discard reserve points with more than $K$ neighbours in
$S$. This costs at most $mC/(K+1)\le N/4$ for sufficiently small
$a$. Write $X$ for the rest and $V_i=X\cap N_H(i)$.
Each $V_i$ is triangle-free, and every point occurs at most $K$
times. Give all points of $X$ initial weight one.

Process $i\in S$ in any fixed order. At its turn let $Z$ be the
current total weight on $V_i$. **Skip the turn if $Z>BC$.**
Otherwise perform the following operation, leaving all weights
outside $V_i$ unchanged.

1. Working on $V_i$, while some point there sees more than
   $Z/s$ weight in the remainder, take its remaining neighbours
   out as a class. Each class is independent, and there are at
   most $s$ classes. Pad to $s$ with empty classes.
2. With probability $1/2$ activate $i$ and zero all of $V_i$.
   With probability $1/4$ keep only the remainder of $V_i$,
   multiplying its weights by four. With probability $1/4$
   keep only a uniform class, multiplying its weights by $4s$.
   Unkept weights in $V_i$ become zero.

The activated points form $J_0$. They have no neighbours of
positive final weight. Each individual weight is a martingale
bounded by $M=(4s)^K\le C^{1/16}$, since $\log(4s)\le2\log\log C$
eventually. This uses the neighbourhood peeling idea from
[SharedHistory](SharedHistory.md). Skipping high **current** mass
lets us activate with constant probability and dispense with the
earlier class history.

### Controlling order and edges together

Write $W$ for total terminal weight. At a processed step the
total change has magnitude at most $4sBC$. Martingale differences
are orthogonal, hence
$$
 \mathbb E W=|X|,\qquad \operatorname{Var} W\le m(4sBC)^2=o(N^2).
$$
For the terminal weighted edge sum $E$ (product of endpoint
weights on each edge, counted once),
$$
               \mathbb E E\le NC/2+2m B^2 C^2/s=O_\eta(NC).       \tag{2}
$$
Indeed edges with one end updated preserve their conditional
expectation. Within $V_i$ only the remainder can retain edges.
Before rescaling their products sum to at most $Z^2/(2s)$.
Their expected sum afterwards is at most $2Z^2/s$. Bound the
increment by this whole amount, even if those edges were already
charged. This proof allows arbitrary overlaps and adaptive skips.

With probability at least $15/16$ we have both $W\ge N/2$ and
$E\le A NC$ for a constant $A=A(\eta)$, by Chebyshev and Markov.
Call this event good. In each good outcome include points of $X$
independently at rates $w_x/M$ using terminal weights. Expected
order is at least $N/(2M)$ and expected edges at most $ANC/M^2$.
Conditional variance of order is at most its mean. Thus some
sample has order at least $N/(4M)$ and at most $4ANC/M^2$ edges.
Its average degree is at most $32AC/M$. The cited estimate gives
an independent set of size at least
$$
       c\frac{N}{4M}\frac{\log(32AC/M+2)}{32AC/M+1}
                    =\Omega_\eta(N\log C/C).
$$
Here $c>0$ is absolute, by convexity and monotonicity of
$\log(x+2)/(x+1)$. Choose and trim such a set to form $I$
in each good outcome.

### Keeping the joint activations

Before conditioning, each skip has probability at most $1/B$
by the martingale means on its fixed $V_i$. Use independent fair
activation bits even on skipped turns, ignoring their outcomes
there. Each pair has probability at least $1/4-2/B$ of joint
activation. After conditioning on good outcomes its probability
is still at least $1/4-2/B-1/16>1/8$. Individual probabilities
$p_i$ are at least $1/2-1/B-1/16>1/4$. Use **one** additional
independent uniform number in $[0,1]$ to retain activated $i$
when the number is at most $1/(4p_i)$. This gives exact individual
probabilities and keeps any joint activation with probability at
least $1/4$. This proves §1.

## 2. A common bill on a cut

In a least failure $G$ of safe cap $C$ and order above $M(C)$,
$M(j)$ denotes the triangle-free Ramsey order at independence at
most $j$. Every neighbourhood is safe, giving the degree bound.
Take a partition $U,V$ and project each crossing forbidden clique
of $G$ to one crossing edge, giving the graph $F$. Use $S,R$
as in §1 inside $U$, with $S$ safe in $G$. Use the constants
for $\eta/2$ to allow restricting the reserve to its cheaper half.
For any $|S|\le r\le\min(C,\lfloor bC\rfloor)$ there is a law
on safe $r$-sets $T=J\cup I'$ with the stated single and pair
bounds on $S$, $I'\subseteq R$, and
$$
                      \Pr(x\in I')\le r/\lceil N/2\rceil.
$$
Indeed for any nonnegative prices on $R$, use the cheapest
$\lceil N/2\rceil$ points as reserve and trim $I$ to $r-|J|$.
Each retained price is at most the total divided by $\lceil N/2\rceil$.
Minimax over price distributions gives a mixture with all the
upper bounds. Its seed probabilities persist by linearity.

Write $d_i$ for degrees in $F$, $q_v=|N_F(v)\cap S|$ and
$B_r=|V|-M(C-r)$. Then
$$
 \boxed{
 B_r+\sum_{v\in V}\max\{0,(q_v-1)/32,q_v/4-1\}
 \le \tfrac14\sum_{i\in S}d_i+
                  \frac{r}{\lceil N/2\rceil}\sum_{x\in R}d_x .}   \tag{3}
$$
Every $T$ has at least $B_r$ distinct contacts by smaller-cap
comparison on $V-N_F(T)$, since a compatible $(C-r+1)$-set
there would give a safe excess. For $q_v>0$ fix one incident
seed. The number of duplicate contacts at $v$ is at least the
number of other selected incident seeds when that first seed
is selected, giving expectation at least $(q_v-1)/32$.
It is also at least the number of selected incident seeds minus
one. Sum the better prices. A strict reverse inequality yields
an actual excess by this same construction. The independent
reserve is found in the original graph, even when $F$ is an
adversarial choice of projections.

## 3. Exact frequencies beyond the earlier scale

Fix $\eta>0$. For any induced $H$ in a least failure with
$N=|H|\ge D\ge\eta C^2/\log C$, every vector of sum $r$ with
$0\le p_i\le r/D$ is realized on intrinsic safe $r$-sets when
$$
                  r=\lfloor c_0 C/(\log\log C)^{1/3}\rfloor       \tag{4}
$$
for a sufficiently small positive $c_0=c_0(\eta)$. Smaller
positive sizes follow by scaling the target up and uniformly
trimming. The [earlier bound](PrescribedMass.md) was
$\Omega(C(\log\log C/\log C)^{1/3})$.

Use the signed-score proof there. Subtract the average of the
highest $D$ scores. It suffices to attain nonnegative sum, since
before shifting this average times $r$ maximizes the score over
the requested box. If more than $m=M(r-1)$ scores are nonnegative,
smaller-cap comparison suffices. Otherwise the positive points
have total score $P$, and each of the top $L=\lfloor D/2\rfloor$
has score at least $-P/(D-L)$, since $m<L$ for large $C$.
The zero case is immediate.

Set $h=\lfloor a C/\log\log C\rfloor$ with §1 constants for
$\eta/4$. While $u>0$ positive points remain, obtain a safe group
of size $g(u)=\max\{j\le h:M(j-1)<u\}$ there. Use §1 with this
group as seed and the top $L$ points outside the group as reserve
(discard its intersection with the top $L$). Some outcome
retains at least $g(u)/4$ seed points. Remove just these points
from the priorities as one part. Each part can be completed to
size $r$ within the cheap reserve since $h\le r\le bC$ eventually.
The completions are separate and may overlap.

By the decreasing summands in the potential of
[PrescribedMass §2](PrescribedMass.md), the number of parts is at most
$$
 4\sum_{i=1}^m 1/g(i)
 \le 4\left(m/h+\sum_{j<h,\ j\ge1} M(j)/(j(j+1))\right)=K.
$$
One part earns at least $P/K$ and its completion costs at most
$rP/(D-L)$. By [Ramsey growth](RankLoss.md),
$rm/(hD)=O_\eta(c_0^3)$ and $rh/(D\log(h+2))=o(1)$.
Thus $rK\le D-L$ for small enough $c_0$. Separation proves (4).

## 4. A lower and upper frequency at linear size

Let $N\ge\eta C^2/\log C$ and choose $h=\lfloor a C/\log\log C\rfloor$
with $a$ small enough for §2 on reserves of order at least $N/2$.
For any $h\le r\le bC$ with $b$ sufficiently small and **any**
nonnegative targets $z_i$ satisfying
$$
             \sum_i z_i=h/4,\qquad \max_i z_i\le h/(2N),
$$
there is a single law on intrinsic safe $r$-sets with
$$
                  z_i\le p_i\le z_i+\frac{2r}{N-h}.                \tag{5}
$$
Indeed draw an intrinsic safe $h$-set with marginals $4z$ by §3,
using $D=\lfloor N/2\rfloor$. Conditional on this set as
seed, apply §2 with the entire complement as reserve, in $H$
itself. The law construction there uses no cut. Each vertex earns
exactly $z_i$ from the seed, and the reserve contribution has
the claimed upper bound. For uniform targets and fixed positive
$r/C$ in this range the floor is $\Omega(C/(N\log\log C))$
and the ceiling is $O(C/N)$. At $N=\Theta(C^2/\log C)$ the
earlier neighbourhood grouping with $f=\Theta(N/C)$ in
[PrescribedMass §4](PrescribedMass.md) gave only order $1/C$
for the floor.

The exact-frequency result is still sublinear. At linear size
§2 protects one prescribed group and §4 supplies two-sided bounds.
Neither proves a favourable cut must exist, and neither proves
the general comparison.

[Checks](reserve_activation.py) exercise the conditional moments,
adaptive skips, common thinning and collision charges.
