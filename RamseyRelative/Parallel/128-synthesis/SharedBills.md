# Paying physical deletions and lost returns in the same sample

A list of large overlapping deletion sets can be cheap even when
**every individual bill is too large** for the average Ramsey
price. Here the users of a deletion may induce arbitrary
four-clique-free graphs. They need not be neighbours of a
single physical point. One independent sample pays both for
actual deletions and for omissions from a proposed return.

The smaller-cap consequence in §1 needs **no Davies input**.
The stronger linear-size version and the application to
[LiveBatches](LiveBatches.md) use that preprint. No consecutive
Ramsey jump hypothesis is needed.

## 1. A deletion test and the obstruction it forces

Fix a four-clique-free graph $G$ of safe rank $C$ and order
$n>M(C)$ at the least failing cap. Safety excludes triangles
and bare edges (edges without any common neighbour). Use
$B_d=n-M(C-d)$, where $M(i)=R(3,i+1)-1$. Thus losing $d$
ranks by induced deletion costs at least $B_d\ge M(d)+1$.
Neighbourhoods are safe, so $\Delta(G)\le C$, and
$n=\Theta(C^2/\log C)$ by [classical Ramsey growth](RankLoss.md)
and the single closed-neighbourhood deletion.

Fix $\eta>0$, $a\ge1$, and let $l=\log C$. Take **any** list
of physical sets $D_j$ of size at most $Cl^a$ and total size
at most $nl^a$, counting repetitions. Fix a common deletion $Y$.
For each candidate $x$ use at most $k$ sets from the list and
a private set $Q_x$ of size at most $q$ containing $x$. Require
that every intrinsic safe selection after these deletions
(including $Y$) can take $x$ back in $G$.

There exist constants $\gamma,\beta>0$ depending only on
$\eta,a$ such that for large $C$, putting
$$
 k=\lfloor\gamma l/\log l\rfloor,\qquad
 r=\lfloor\beta C/l\rfloor,
$$
the following inequality rules out $\eta n$ or more such candidates
$$
        |Y|+rq+4n/l^4 < B_r.                                    \tag{1}
$$
Here and below a displayed impossibility assumes the stated
return certificates exist. The proof exhibits one deletion of
rank cost at least $r$. In particular the numerical inequality in (1) holds for
$|Y|\le c n/l^2,\ q\le cC/l^2$ with sufficiently small $c>0$
since $M(r)=\Omega_\beta(n/l^2)$.

With [Davies et al., Theorem 1.7](https://arxiv.org/pdf/2611.04297#page=5)
one may take $r=\lfloor\beta C\rfloor$ instead, with another
$\beta>0$. This allows $|Y|\le cn$ and $q\le cC/l$.
In either case the exception fraction is arbitrary, with
constants chosen before $C$.

**Physical interpretation.** A record for $x$ is a bare
neighbour, or the three other points of an induced diamond
having $x$ as tip. A bill containing $x$ works precisely when
its other points meet all records. Indeed a surviving opposite
edge can block only with a surviving tip, and such a pair by
itself tests necessity. This is the [CommonTipCost](CommonTipCost.md)
criterion. It accounts for all ways of losing the last support.

Partition the graph arbitrarily into cells of size at most
$Cl^a$. Outside fewer than $\eta n$ labels, one can choose at
least $\lfloor k/3\rfloor$ records at **each** label, no cell
used by two of its records. This remains true after the common
veto $Y$ and any private veto of $q-1$ points per label under
(1). Otherwise take a maximal such family and pay all cells
it uses. This would cover every remaining record at that label.
More strongly, after paying any $k$ cells, a maximal disjoint
packing of the remaining records avoiding $Y$ has size at least
$\lceil q/3\rceil$ (without the private veto), by using its
union as the private veto if smaller. These are simultaneous
statements for one partition, with the bad labels allowed to
depend on the partition and $Y$.

### Simultaneous assignments with bounded use

For the same partition take $q=\lfloor cC/l^2\rfloor$,
$y=\lfloor cn/l^2\rfloor$ in the elementary version, or
$q=\lfloor cC/l\rfloor$, $y=\lfloor cn\rfloor$ with the
preprint, choosing $c$ so (1) holds at $|Y|=y$. Put
$t=\lfloor k/3\rfloor$, $m=\lfloor(q-1)/3\rfloor$.
There is **one assignment** to all but fewer than $\eta n$
labels with the following properties.

* Each assigned label has $m$ mutually disjoint records.
  Each cell is touched by at most $\lceil m/t\rceil$ of
  these records at that label.
* Any physical resource is used in at most $\lceil3nm/y\rceil$
  records globally, hence $O(C)$ in the elementary version
  and $O(C/l)$ in the other.

Process labels once, greedily choosing records at a label in
rounds of $t$ (possibly a shorter last round). Avoid every
resource already used at this label and every cell touched
within this round. Also avoid points whose global load reached
$\lceil3nm/y\rceil$. Stop at the first failed choice for that
label, retaining the loads even on a failure. The final
saturated set has size at most $y$. At any failure this
**same final set** together with the at most $k$ cells in
the current round and at most $q-1$ privately used resources
hits every record of the failed label. Apply (1) once with
that final set as $Y$. This proves the assertion without a
union bound over adaptive histories. The assignment does not
assert that the records at a label coexist on a selection.

## 2. Sampling with two rounds of neighbourhood removal

Here is a finite estimate. Work on a four-clique-free graph
on $N$ candidates of maximum degree at most $C$, with each
candidate requesting at most $k\ge1$ indices. Give index $j$
price $c_j\ge0$, and write $W=\sum c_j$. Take $0<p<1$ and
any positive thresholds $H_j$. Write $V_j$ for the requesting
vertices. Set
$$
 A=pC/(4k),\quad h_j=\max(1,\lceil H_j/A\rceil),\quad
 g_j=2h_j^2,\quad R_j=4h_jg_j/p,\qquad
 M_*=\max_x\prod_{j:x\in V_j}R_j .
$$
Ignore unused indices. Use
$$
 V=\sum_j R_jH_j|V_j|,\quad
 P=pW+\sum_j c_j|V_j|/H_j .
$$
Take $N,C\ge1$. For any budget $b$ let $\delta$ bound the probability that the
procedure below pays more than $b$. For example $\delta=P/b$
suffices for $b>0$. A stronger bound used below is
$$
 \delta=\frac{V}{N^2}+\frac{p\sum_j c_j^2}{u^2},
 \quad b=pW+u+2kN\max_j(c_j/H_j),\qquad u>0 .                      \tag{2}
$$
Use zero for an empty maximum.

If $M_*\delta\le1/4$, there is a law on independent sets $I$
always paying at most $b$ for the union of their requests, with
$$
 \boxed{\Pr(x\in I)\ \ge\
 \frac{1}{2M_*(D+1)},\qquad D=\lceil 8C/M_*\rceil .}               \tag{3}
$$
With the weighted independence input of
[LinearFrequencies §1](LinearFrequencies.md), replace the numerator
one by $\kappa\log(D+2)$, for
an absolute $\kappa>0$. In particular the guarantee holds
simultaneously for arbitrary nonnegative recovery rewards. By
thinning, any smaller vector of marginal targets is also possible.

**Proof.** Maintain nonnegative weights starting at one.
Process each index once. If its total current user weight $Z$
exceeds $H_j$, pay it outright without changing weights.
Otherwise pay with probability $p$, zeroing all its users on
nonpayment. Outside users nothing changes. On payment do the
following, using the weights before the step. Suppress $j$ on
$h,g$.

* While a remaining vertex sees more than $A$ weight among
  remaining neighbours, remove those neighbours as one class.
  There are at most $h$ such classes. Each is triangle-free.
* With conditional probability $1/2$ keep only the remainder,
  scaling by $2/p$. Otherwise choose one of the $h$ classes
  uniformly, padding with empties.
* In the chosen class repeat the removal with threshold
  $A/(2h)$. At most $g$ classes result since $Z\le hA$.
  These second classes are independent. With equal probability
  keep the inner remainder scaled by $4h/p$, or one uniform
  second class out of $g$ scaled by $4hg/p$. Zero all other
  users.

Every individual weight has its previous conditional mean,
and never exceeds $M_*$. Thus expected payment is at most $P$
by Markov on the mass before each step.

**Payment tail.** Toss independent payment coins even on the
high-mass steps, where the result is ignored. Their total price
has mean $pW$ and variance at most $p\sum c_j^2$. The extra
price of all forced payments is at most
$\max_j(c_j/H_j)\sum_j Z_j$, where $Z_j$ is user mass just
before index $j$.

The predictable totals $Z_j$ need not be independent. Reveal
them successively and add to their running sum the current
mass of each vertex times its number of still unprocessed
requests. This is a martingale from $\sum_j |V_j|\le kN$ to
$\sum_j Z_j$. Indeed each increment is the change of weight
on current users times their respective **future** request
counts, summed over users. The new count-weighted mass of these
users is nonnegative, at most $kR_jH_j$ on a random update and
has conditional mean at most $kZ_j$. Hence conditional variance
is at most $k^2 R_jH_j Z_j$, and is zero for a forced payment.
The terminal variance is at most $k^2 V$. Chebyshev for both
sums proves (2).

**Keeping every individual frequency.** For each fixed $x$
track the sum of $w_xw_y$ over neighbours $y$. Products with
one end updated preserve conditional expectation. Within the
users, if $x$ belongs to the outer remainder the expected new
incident product sum there is at most $2Aw_x/p$ by the weighted
degree cutoff. In an inner remainder the bound is
$(4h/p)(A/(2h))w_x$. A second class has no edges. Charging
the entire new internal sum on random updates and zero increment
on forced ones gives
$$
                 \mathbb E\sum_{y\sim x} w_xw_y
                 \le C+2kA/p\le 2C.
$$
This is why a single round of removal as in
[ReserveActivation](ReserveActivation.md) need not suffice for
arbitrary user graphs.

Discard outcomes over budget, outputting the empty set there.
This loses at most $M_*\delta\le1/4$ in expected weight at
**each** vertex. Sample independently at rates $w_x/M_*$
on remaining outcomes. Each vertex now occurs with probability
at least $3/(4M_*)$. Its expected incident sampled edge count
is at most $2C/M_*^2$, so discarding all vertices of sampled
degree above $D$ loses at most another $1/(4M_*)$ in probability.
All surviving requests were paid since a nonpayment zeroed
all users. Take a uniform colour class from a greedy
$(D+1)$-colouring. This gives (3). Alternatively the weighted
bound on the remaining induced graph gives a law with every
conditional marginal at least $\kappa\log(D+2)/(D+1)$ by
convex separation, proving the improvement.

## 3. Paying at two different scales

Give an index both a physical set $D_j$ as in §1 and an omission
list $O_j$ of at most $l^a$ positions, with total omission list
length at most $Cl^a$. Either part may be empty. Set
$$
 c_j=|D_j|/n+|O_j|/C,\qquad
 p=\tfrac12 l^{-a-4},\qquad H_j=l^4 k N c_j
$$
for nonzero prices. Pay free indices automatically. Here
$\eta n\le N\le n$. Then $pW\le l^{-4}$. We have
$H_j=O(C l^{a+5})$ and $R_j\le l^{O_a(1)}$. For small enough
$\gamma>0$, $M_*\le C^{1/4}$. Taking $u=l^{-4}$ in (2) gives
$b\le4/l^4$ and
$$
 \delta\le O(C l^{O_a(1)}/N)
              +l^8 pW\max_j c_j=O(l^{O_a(1)}/C).
$$
Here $\max c_j=O(l^{a+1}/C)$. Thus $M_*\delta=o(1)$.
The law always costs at most $4n/l^4$ physical points and
$4C/l^4$ omitted positions, simultaneously. It offers every
candidate probability $\Omega(1/C)$, or $\Omega(l/C)$ with
[Davies et al., Theorem 1.7](https://arxiv.org/pdf/2611.04297#page=5).
In particular some outcome has at least $r$ candidates in
the respective regimes of §1.

Choose such an outcome and trim to $r$ candidates $I$.
Delete $Y$, the requested physical
sets and all $Q_x$ for $x\in I$. Every intrinsic selection of
the remainder is intrinsic on restoring to any one candidate's
host. Each candidate can therefore return in $G$. Since $I$
is independent these returns coexist. The rank drops by at
least $r$, proving (1).

**Adaptive extra returns.** More generally suppose after $Y$
a surviving selection $T$ admits $s$ additional points $S(T)$
indexed by fixed positions, disjoint from $T$ and the candidate
pool, with $T\cup S(T)$ originally safe. This need only hold
for $|T|\ge C-d+1$ intrinsic in $G-Y$. For each candidate $x$
test every such $T$ still intrinsic after its private and
requested physical deletions. Require that $x$ can join
$T$ and the part of $S(T)$ outside its requested omission lists
in $G$. The indexed points may change with $T$. Then for
$1\le d\le C$ a direct smaller-cap reduction follows from
$$
 d\le s+r-4C/l^4,\qquad |Y|+rq+4n/l^4<B_d.                       \tag{4}
$$
Indeed a hypothetical large survivor in the common remainder
passes every individual test with the **same** $S(T)$. Omit
the union of the requested positions, then use independence.
There is no need to pay for all private tests on disjoint
copies of the graph.

### Unequal private costs, with no choice of a common cutoff

In the universal case of §1 keep the individual $Q_x$. In the
finite test normalize prices to dominate $|D_j|/n$. Let $\pi$
be the marginal lower bound in (3), with either input. For
every $\lambda\ge0$ put
$$
 h(\lambda)=\max_{0\le i\le C}(\lambda i-B_i),\qquad B_0=0.
$$
Then in a first failure
$$
 \boxed{\pi\sum_x(\lambda-|Q_x|)_+
          \le |Y|+nb+h(\lambda).}                                  \tag{5}
$$
Indeed drop candidates with negative reward from each outcome.
For the remaining $I$ the actual deletion costs at least
$B_{|I|}\ge\lambda |I|-h(\lambda)$. Its cost is at most
$|Y|+nb+\sum_{x\in I}|Q_x|$. Take expectations. A violation
therefore gives a funded reduction at some realized size.
This uses a lower affine bound valid at **all** sizes, without
monotonicity of the individual jumps.

For overlap among private sets one can instead prescribe any
$0\le p_x\le\pi$ by thinning. The same argument gives
$$
 \lambda\sum_x p_x-h(\lambda)\le
 |Y|+nb+\sum_{v\notin Y}\min(1,\sum_{x:v\in Q_x}p_x).
$$
Only the shared indices use the hard budget. The private union
is charged in expectation. Thus shared tips in different private
bills still count just once.

## 4. Consequence on a surviving selection

Use the preprint version. In any originally safe $T$ of size
at least $(1-\xi)C$ consider outsider requests to omit subsets
of $T$, with the omission budgets of §3. For sufficiently
small $\xi>0$ fewer than $\eta n$ outsiders can each enter
after at most $k$ such requests. Otherwise the sample gives
$r=\lfloor\beta C\rfloor$ entrants simultaneously for at most
$4C/l^4$ losses, contradicting the cap. Here no physical
deletions or rank comparison are used.

In particular with singleton lists containing each point once,
all but $\eta n$ outsiders have either at least $k/3$ original
bare neighbours or a matching of at least $k/3$ opposite edges
on $T$. Otherwise take all bare neighbours and both ends of a
maximal matching. This improves the square-root matching scale
of [AdaptiveSampling](AdaptiveSampling.md) while also permitting
arbitrary user graphs for the grouped version.

For example the ordered proof in [LiveBatches §3](LiveBatches.md)
now works with $L=\lfloor k/16\rfloor$, taking the exceptional
fraction there and reducing constants as needed. Keep the
one-edge stall charge and $m=\lfloor\gamma' C/l\rfloor$.
Then $9mL=o(C)$, so no other budget increases. Every originally
safe $U$ omits at least $\Omega(l/\log l)$ distinct selected
points per taken label, summed over the independent labels in
one batch. Those labels alone still need not supply the
low-cost physical lists of (1) or (4).

The missing step is to force economical common lists for a
large family of actual returns, or to turn their required
dispersion into a different reduction. The theorem does not
settle the comparison. [Checks](shared_bills.py) exercise the
two rounds, skips, and mixed returns on actual forbidden sets.
