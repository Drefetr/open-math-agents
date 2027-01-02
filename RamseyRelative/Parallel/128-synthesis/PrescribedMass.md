# Prescribing frequencies in a single safe-set law

[WeightedFans](WeightedFans.md) puts an upper bound on the
largest marginal. In the dispersed regime there is a different
question. Given desired marginals in advance, can **all** of
them be realized exactly by sets of one prescribed size? This
matters when charging contacts at unequal rates, or when some
specific simultaneous selections have already been committed.

Here is a sufficient theorem from Ramsey order. In particular on
any fixed positive fraction of a least failure the uniform law
on vertices can be realized by intrinsic safe sets of size
$$
       \Omega\left(C(\log\log C/\log C)^{1/3}\right).
$$
Uniform here means equal inclusion probabilities, not equal
probabilities on the sets. We also give lower and upper marginals
in one law at sizes closer to the cap.

## 1. Finite test

Take a four-clique-free graph $G$ of safe cap $C$ at the least
failure. Safety excludes triangles and edges on no triangle.
Write $M(i)$ for triangle-free Ramsey order, $M(0)=0$. In
**every** induced subgraph of order above $M(i)$, $i<C$, there
is an intrinsically safe $(i+1)$-set. Restoring vertices preserves
its safety. Every closed neighbourhood has size at most $d=C+1$
because open neighbourhoods are safe. Only these facts are used.

Fix any induced $H$ of order $N$ and integers $1\le r\le C$,
$r\le D\le N$. Write $m=M(r-1)$. Choose a reserve size $L<D$,
and $1\le f\le h\le r$, with
$$
                    L-fd>m.                                      \tag{1}
$$
Either take $h=f$, or require
$$
   2h\le C,\quad L\ge8d,\qquad
              (L/2)3^{-4hd/L}>m.                                 \tag{2}
$$
For a positive integer $i\le r$ set
$$
        E_i=\sum_{j=1}^{i-1}\frac{M(j)}{j(j+1)}.
$$
Define the following upper bound for the number of groups on
$u$ vertices
$$
 K(u)=
 \begin{cases}
  u/f+E_f,&h=f,\\
  u/h+\min(u,M(2h-1))(1/f-1/h)+E_f,&h>f .
 \end{cases}                                                     \tag{3}
$$

**Prescribed mass theorem.** If
$$
                         r K(m)\le D-L,                           \tag{4}
$$
every vector $p\ge0$ with $\sum p_i=r$ and $\max p_i\le r/D$
is the inclusion vector of one law on intrinsic safe $r$-sets
of $H$. Zeros and arbitrary nonuniform requests are allowed.
Equivalently, the convex hull of these incidence vectors contains
the whole indicated slice of the box.

**Two-sided version.** Without (4), if (1) and the applicable
choice for (2) hold, there is a law with
$$
                 1/K(N)\le p_i\le r/(N-L)                        \tag{5}
$$
at every vertex. Only $L<N$ is needed for this version.

## 2. Grouping priorities while preserving a reserve

Fix **any** $L$ points $R$ of $H$. An arbitrary set of $u$
priority points can be partitioned into at most $K(u)$ nonempty
safe groups $J$, each of size at most $r$, such that
$$
                       |R-N_H[J]|>m.                             \tag{6}
$$
The reserve can overlap the priority set. In (6) use the closed
neighbourhood of the entire group.

If $h>f$ and more than $M(2h-1)$ priorities remain, take $2h$
of them jointly safe. Their closed neighbourhoods have at most
$2hd$ incidences in $R$. At least $L/2$ reserve points see at
most $4hd/L\le h/2$ of these candidates, counting equality
with a candidate as seeing it. Choose a uniform $h$-subset of
the candidates. A point seeing $j\le h/2$ survives with probability
$$
        \frac{\binom{2h-j}h}{\binom{2h}h}
          =\prod_{a=0}^{j-1}\frac{h-a}{2h-a}\ge3^{-j}.
$$
By (2) the expected remaining order exceeds $m$. Use a successful
group, remove its priorities only, and repeat with the **same**
reserve. Each completion will be tested separately.

For the remaining $v$ priorities use groups of size at most $f$,
which satisfy (6) by (1). At remaining order $s$ take a safe
group of size $g(s)=\max\{j\le f:M(j-1)<s\}$. Its removal costs
at least one unit of the potential $\sum_{i=1}^s 1/g(i)$ by
monotonicity. The initial potential is at most $v/f+E_f$ by
summing the increments $1/j-1/(j+1)$ for $i\le M(j)$. Adding
$(u-v)/h$ proves (3). If no large group phase is used, take
$v=u$.

Each such $J$ extends to an intrinsic safe $r$-set in $H$ using
only points of $R-N_H[J]$. This follows by comparison at $r-1$
and trimming, since the two parts are anticomplete. It uses
actual witnesses in $H$, including for groups selected earlier.

## 3. Signed scores give one simultaneous law

For any real scores, subtract the average score of the highest
$D$ vertices. It suffices to find one response of nonnegative
shifted score, since the maximum dot product on the requested
box puts $r/D$ on these $D$ vertices. Separation of finite
convex sets then proves the theorem.

If more than $m$ scores are nonnegative we are done by comparison.
Otherwise let $P$ be the positive points. Their total score $a$
equals the absolute negative mass among the highest $D$, since
$|P|\le m<D$. Take the highest $L$ as reserve. Each has score
at least $-a/(D-L)$, by counting lower scores within the top $D$.
If $a=0$ the top $D$ are all zero and $D>m$ suffices. Otherwise
group $P$ by §2. One group weighs at least $a/K(m)$. Completing
it costs at most $ra/(D-L)$, proving the claim by (4).

For (5) use unshifted scores with positive mass $a$ and absolute
negative mass $b$. Choose the highest $L$ of all $N$ points.
The same proof gives a response worth at least
$a/K(N)-rb/(N-L)$, using the empty group if $a=0$. This is the
**minimum** score over the box in (5) before imposing a sum.
Its lower endpoint is at most $r/N$ by (3). Separation implies
the box meets the response hull, and every point in that hull
already has sum $r$.

## 4. Scales and two uses

Use the [Ramsey growth bounds as in RankLoss](RankLoss.md),
$M(j)=\Theta(j^2/\log(j+2))$. Fix $\eta>0$, $N\ge D\ge
\eta M(C)$, and take, with integer rounding down,
$$
 r=cC(\log\log C/\log C)^{1/3},\quad L=\lfloor D/2\rfloor,\quad
 f=\lfloor L/(4d)\rfloor,\quad h=\lfloor a(L/d)\log\log C\rfloor .
$$
Here one may first restrict $D$ to $\lceil\eta M(C)\rceil$,
since a smaller $D$ allows a larger box. Thus $L=\Theta_\eta(C^2/
\log C)$. For sufficiently small fixed $a>0$ with $4a\log3<2/3$,
(2) holds since $m/L=O_\eta(c^2(\log\log C/\log C)^{2/3})$.
Condition (1) also holds. The leading ratio $rm/(hL)$ is
$O_{\eta,a}(c^3)$ and
$$
 \frac{r}{L}\left(\frac{M(2h-1)}f+E_f\right)=o(1)
$$
by $E_f=O(f/\log(f+2))$. Choose $c>0$ sufficiently small. This
proves (4) for large $C$. The reserve sampling in (2) supplies
the factor $(\log\log C)^{1/3}$ over using only (1).

Closer to the cap, take $N>M(r-1)$, $B=N-M(r-1)\ge4d$,
$L=N-\lfloor B/2\rfloor$, and $h=f=\min(r,\lfloor B/(4d)\rfloor)$.
Then (5) gives a positive floor $1/(N/f+E_f)$ together with
ceiling $r/\lfloor B/2\rfloor$. In particular the ceiling tends
to zero when $B/C\to\infty$. This does not give exact uniformity
in that range.

**Committing actual selections.** Given desired probabilities
$p$ of sum $r$, first prescribe a subprobability law of mass
$\beta<1$ on actual safe $r$-sets, with loads $z$. Whenever
$$
                    0\le p_i-z_i\le(1-\beta)r/D
$$
and (4) holds, complete the law exactly by applying the theorem
to $(p-z)/(1-\beta)$. For example with $p_i=r/N$ and $D\le N/2$
one may assign probability $r/N$ to each of any disjoint list
of responses of total mass at most $1/2$. This retains their
simultaneous choices without forcing independent inclusion of
their individual points.

**Recovery price.** Let $V(G)=U\sqcup V$, $H=G[U]$, and project
each original crossing forbidden clique onto any one crossing
edge, giving a bipartite contact graph $E$. For any law completed
above, every sampled response $J$ must have at least
$|V|-M(C-r)$ distinct neighbours in $E$. Otherwise an intrinsic
safe $(C-r+1)$-set off these contacts on the other shore combines
with $J$ to exceed the cap. In particular, writing $d_i$ for the
contact degrees on $U$,
$$
 \sum_i p_i d_i\ \ge\ |V|-M(C-r)
   +\sum_J \beta_J\left(\sum_{i\in J}d_i-|N_E(J)|\right).           \tag{7}
$$
Here $\beta_J$ are the precommitted masses only. The omitted
collision terms are nonnegative. A strict reverse inequality
produces a compatible pair on the original cut. The test can be
weak, especially when $|V|\le M(C-r)$. It does not imply that
a profitable cut exists. The principal gain over just selecting
one cheap set is the exact simultaneous law itself.

The argument neither proves the comparison nor gives a new
numerical endpoint. [Checks](prescribed_mass.py) exercise the
finite grouping, signed-score and completion claims.
