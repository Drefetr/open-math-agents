# Combining cheap groups forces a payment into every prescribed maximum

The inexpensive groups of [SampledPayments](SampledPayments.md)
cannot cover a typical sample in that proof. Randomly keep **whole groups** and
then discard users at crossing edges. The original payments
still work, even if their supports overlap arbitrarily. This
gives one large cheap insertion, forbidden by the sampling
bound. We can remove all cheap groups at once by discarding
a small fraction of labels.

The resulting price holds on **every safe subset** of one
sample much larger than the cap. Unlike disjoint reservations,
it need only serve the labels that participate together.
At maximum order this settles the existence of a positive
disjoint comparative payment into a prescribed maximum, with a
growing margin, even simultaneously for many prescribed maxima.
The subsequent conversion to order is still open.

## 1. Finite combination lemma

Work in a four-clique-free graph $G$ of safe rank $C$. Original
safe sets avoid triangles and bare edges. Fix a safe bank $R$
and labels $X$ outside it. Write
$$
 p_R(Y)=\min\{|A|: A\subseteq R,\ (R-A)\cup Y\text{ originally safe}\}
$$
for safe $Y\subseteq X$. A group is cheap if it is nonempty,
safe and costs at most $k$ times its size, where $k\ge1$.

Suppose **no** safe $Y\subseteq X$ of size at least $b>0$
has $p_R(Y)\le 2k|Y|$. Write $e=e(G[X])$. For every disjoint
packing of cheap groups of total size $m$,
$$
              \boxed{m\le b/p+2pe\qquad(0<p\le1).}                 \tag{1}
$$
In particular $m\le 2b+2\sqrt{2be}$. Removing the union of a
maximal packing leaves no cheap group. For several banks apply
this separately in the **same** $X$ and discard the union of
their removed sets.

**Proof.** Keep each group independently with probability $p$.
Let $V$ be the number of retained users and $E$ the number of
edges between different retained groups. Delete one endpoint
of each such edge, counting repeated deletions once. The survivors
are safe together with the bank minus the union of all retained
payments. A new mixed forbidden clique using two different
groups would have an edge between them. Within each group
the old certificate works by restriction. If $V-2E\ge b$, the
surviving size is at least $b$ and at least $V/2$, while the
payment is at most $kV$. This contradicts the hypothesis.
Taking expectations gives (1), since the edge expectation
is at most $p^2e$. Use $p=\min(1,\sqrt{b/(2e)})$, or one at
$e=0$.

One can count only edges between groups picked as follows.
For every original forbidden clique in the bank and the packed
groups meeting at least two groups, project it onto one edge
between those groups. Take the union without multiplicities.
It suffices to use the size of that union for $e$ in (1).
No assumption about the compatibility of nomination choices
across groups is needed.

## 2. A sample with hereditary payment bounds

Suppose $n=|V(G)|\ge M(C)$, the triangle-free Ramsey order,
and let $C$ be sufficiently large. Put
$$
 g=\log C/\log\log C,\quad w=\sqrt g,\quad
 4\le k\le g^{1/4-\epsilon},\quad
 L=\exp(c w/k^2),\quad B=\exp(c w/k),
$$
where $0<\epsilon<1/4$ is fixed, $k$ is integral, and $c>0$
is sufficiently small. Given at most $L^{1/4}$ prescribed
maxima, possibly overlapping, and any fixed positive-density
pool, there is one sample $I$ in that pool outside all the
maxima with
$$
 |I|\ge CB,\qquad
 \boxed{\quad p_R(Y)>k|Y|\quad
    \text{for every prescribed }R,\quad
    \varnothing\ne Y\subseteq I\text{ originally safe}.\quad}    \tag{2}
$$
Assume at least one bank. In particular every safe selection
meets $I$ in fewer than $C/k$ points. At fixed $k$, $L$ and
$B$ exceed every fixed power of $\log C$. Alternatively $k$
can grow as indicated.

### Sampling proof

We use only the mixed pair and triple estimate from
[MixedConflicts §1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover)
and the classical lower bound $M(C)=\Omega(C^2/\log C)$ as
in [RankLoss](RankLoss.md). No preprint bound on independence
in four-clique-free graphs is required. Each neighbourhood is
safe so maximum degree is at most $C$, and greedy independence
gives $n\le C(C+1)$. Excluding the banks costs $o(n)$ points.
Let $U$ denote the remaining pool of size $N=\Omega(n)$.
Sample $m_0=\lceil 2CB\rceil$ points $X$ uniformly from $U$.

We detail the parameters for a growing multiplier. With
probability $1-o(1)$, simultaneously for all banks there is
no $2k$-cheap set of size $s\ge b=C/L$ in $X$. For a fixed
bank, size $b\le s\le C$ and deletion $D\subseteq R$ of size
at most $a=2ks$, consider all sets in $U$ that fit with $R-D$.
Remove individually impossible points. The remaining constraints
are pairs and triples of host cliques, and the feasible rank
is at most $a$ since $R$ was maximum. We may use the possibly
loose rank bound $a$ even if $a>C$.

As in [SampledPayments §3](SampledPayments.md#3-why-the-sample-works),
reduce the domain to size at most
$$
                    N_*=N\exp(-\eta w/k)
$$
with a record of at most $s/16$ selected vertices, for a
sufficiently small constant $\eta>0$. In detail every phase
halving the current domain down to this threshold costs at
most $K a/w$ records by that pair and triangle procedure.
Its hypotheses hold uniformly since
$a=C^{1+o(1)}$, $\log a/\log\log a=\Theta(g)$ and
$N_*\ge a^{3/2}$. The total cost is at most
$K(a/w)(1+\eta w/(k\log 2))\le s/16$ by choosing $\eta$ small
first. The final domain is determined by the unordered record.
This is a deterministic statement for each feasible set and
does not require choosing its payments before the sample.

For fixed $R,s,D$ the probability of a feasible $s$-set in
$X$ is thus at most
$$
   \sum_{i\le s/16}\binom{m_0}{i}
       \binom{m_0}{\lceil s/2\rceil}
       (2N_*/N)^{\lceil s/2\rceil}.
$$
Indeed for each possible record condition on its inclusion.
The other sample points are uniform off the record and at
least $\lceil s/2\rceil$ of them must lie in the final domain.
The sum of inclusion probabilities over records of size $i$
is at most $\binom{m_0}i$. Since
$\log(m_0/s)\le O(1)+cw/k+cw/k^2$, the log probability is
at most $-\eta sw/(4k)$ for $c$ small enough. The log count
of deletions is at most $2ks\log(eC/s)+O(ks)$, also when
$2ks\ge C$. This is at most $2csw/k+O(ks)$ and $k^2=o(w)$.
Summing over deletions, sizes and banks proves the assertion.

Also $\mathbb E e(G[X])=O(m_0^2\log C/C)$ by the degree and
order bounds. Fix an outcome satisfying the assertion and
this edge bound with a larger constant, by Markov. By (1)
the total discarded fraction over all banks is at most
$$
 O\left(L^{1/4}\left(\frac{1}{BL}
                       +\sqrt{\frac{\log C}{L}}\right)\right)=o(1).
$$
Here $\log L\ge c g^{2\epsilon}$ dominates $\log\log C$.
This proves (2). In particular the small-group obstruction
is excluded without estimating separate high and low loads.

## 3. Forcing the labels to participate

Use a graph of maximum order $L(C)$ at the least failing cap
as in [DistanceRecovery](DistanceRecovery.md). This extremal
order function is distinct from the sampling parameter $L$.
Set $q=\lfloor B/20\rfloor$, and let $A$ be the union of the
prescribed maxima. In the original graph fix any further veto
$Z$ of at most $qC$ vertices. Choose **any** independent seed
$P$ of size $q$ outside $A\cup Z$. Such a seed exists by the
degree and order bounds. It can also be chosen inside $I-Z$
by the same greedy bound.

There are $q$ selections $T_i=P\cup U_i$ intrinsically safe in
$G-(A\cup Z)$ with the $U_i$ pairwise disjoint and anticomplete
to $P$ (no assertion of anticompleteness between different
$U_i$). In each, let $Y_i=U_i\cap I$, $s_i=|Y_i|$ and
$d_i=C-|T_i|$. Then
$$
    q+d_i<s_i<C/k,\qquad
    p_R(Y_i)-s_i-d_i>(k-2)s_i+q                                 \tag{3}
$$
for **every** prescribed bank $R$. In particular with growing
$k$ all deficits are $o(C)$. The same $Y_i$ works for all the
banks. The result is for every choice of seed and veto, with
the selections chosen afterwards.

**Proof.** Apply the [conditional copy test](ConditionalCopies.md#1-a-common-price-for-exclusion).
Before step $i$ remove $A,Z$, the entire closed neighbourhood
of $P$ and all earlier $U_j$. The total bill $K$ is at most
$$
           L^{1/4}C+qC+q(C+1)+(q-1)C< |I|/2.
$$
Double every surviving label of $I$ by independent twins with
complete adjacency over surviving edges. This gives a
four-clique-free graph of order at least $n+|I|-2K>n$.
If the cap holds this is the order gain. Otherwise an excess
projects to an intrinsic selection $U_i$ in the remainder with
$|U_i|+s_i>C$. Indeed bare edges stay bare between fibres and
triangles lift. Returning $P$ is valid even in $G-(A\cup Z)$,
since it is independent and has no contact with $U_i$.
This gives $s_i>q+d_i$. Now (2) gives the other inequalities.

### Simultaneous witnesses with no fixed reservation

For a fixed $i,R$ project every original forbidden clique in
$R\cup Y_i$ to any edge between its two parts. For **every**
projection, $k$ copies of each label can be matched to distinct
points of $R$. Indeed for any subset $J\subseteq Y_i$, the
neighbours of $J$ in this projection pay for $J$, because
every original conflict contained in $R\cup J$ projects from
a point of $J$. Apply (2) and Hall. One can even veto one
arbitrary bank point. Neither the matching nor its unprojected
cliques are asserted disjoint between different selections.
The point of (2) is that the same sample works before knowing
which labels participate. A fixed disjoint allocation for all
of $I$ would exceed the bank size.

## 4. Charging selected terminals without deleting the bank

For an order test go back to the **whole original graph**.
No seed or initial deletion is required. Fix any nonempty
menu $D\subseteq I$ and integer $1\le h\le k-1$. For each
originally safe $S$ write $Y=S\cap D$, $s=|Y|$ and
$d=C-|S|$. Consider only active selections, those with $hs>d$.
It suffices to use inclusion-maximal ones.

For each such $S$ choose **any** one prescribed bank $R$.
Project every forbidden clique in $R\cup Y$ to a point of
$R-S$ in the clique. This is possible by safety of $S$.
Let $P$ be the set of projected points. They form a payment,
so $|P|\ge ks+1$. All are neighbours of $Y$.

Now take every original forbidden clique in $P\cup(S-Y)$
and project it onto one edge between $P$ and $S-(Y\cup R)$.
Such an edge exists since $P\cup(S\cap R)$ is safe in the
original bank and $S-Y$ is safe. A vertex cover of the chosen
edges leaves a safe set. Thus the matching number is at least
$$
                 |P|+|S|-s-C\ge (k-1)s+1-d .                    \tag{4}
$$
Reserve that many distinct matched terminals in $S-(Y\cup R)$,
each with its actual two-edge path from a label through $P$.
The first labels can repeat. Every terminal lies outside the
menu, even if $S$ meets the bank. No choice of the other
selections is used in (4).

Let $Z$ be the union of the reserved terminals. If there are
active selections, put $a$ equal to the minimum active $s$,
and put $u=(k-1-h)a+1$. We obtain an actual graph at cap at
most $C$ of order at least
$$
                      n+h|D|-|Z|+u.                              \tag{5}
$$
Indeed keep any $u$ points of $Z$, delete the rest and give
each point of $D$ another $h$ independent twins. Every active
$S$ loses at least $hs-d$ points by (4). Any safe output
projects into an original maximal safe set, since deleting
points cannot create a tip on an original bare edge. The
bound on lost points pays for all copies in an active set,
and inactive sets already fit. This is the refund argument
of [FullStarts §2](FullStarts.md#2-many-hits-pay-for-a-smaller-deletion)
with terminals obtained from the **same prescribed banks**.
If no selection is active, double or multiply directly without
deletions.

In particular at maximum order, with $h=k-1$ every nonempty
menu requires
$$
                         |Z|\ge(k-1)|D|+1.                        \tag{6}
$$
The bank, projections and matching can all depend on the
selection and the menu. Only the final deletion is common.
A useful equivalent obstruction at the level of the test is
that given any proposed set of $(k-1)|D|$ or fewer nonmenu
points, **one** active selection resists using only these
terminals for every bank and every choice in (4). Otherwise
make the successful choices separately and use (5).

For example, fix a bank and take the directed relation from
labels to all possible terminals via the two actual witnesses
above, pooling across menus. Its external neighbourhood on
every nonempty $D$ has size at least $(k-1)|D|+1$. Even
after vetoing one terminal it therefore has a matching serving
$k-1$ requests at each label by Hall. A matched terminal can
itself be a label outside the menu on which its path arose.
Different paths in this last matching need not occur on one
selection or have different intermediate bank points.

Formula (5) is a sufficient conversion. We have not forced a
small enough union of terminals. The comparison in (3) is
unconditional under the maximum-order hypothesis, while a
universal order gain remains open.

[Finite checks](combining_groups.py) exercise the combination
inequality, projections with overlapping selections, copy
construction and terminal refund. The uniform asymptotic
results are paper proofs.
