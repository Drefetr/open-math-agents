# A weighted cover bound and a choice between separation and fresh points

At a full opening, [SharedTemplate](SharedTemplate.md) required a growing number of covering sets. We now charge a set according to the extra room it leaves in the decoded comparison. This produces an exponential weight in the deficit fraction. Different weights are valid **in one assignment**.

As a consequence, at any scale $s$ from a large constant times $b\log\log C/\log C$ to $b/8$, either there are $\exp(\Omega(s\log C/b))$ separated maximal selections, or shallow maximal selections can avoid most of any prescribed region of order $O(Cb/s)$ with a suitable constant. This uses only selections of deficit below $b$ in the actual opening.

## 1. The weighted theorem

Use a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failing cap. Here $M$ denotes triangle-free Ramsey order. Delete any $\sqrt C\le k\le C$ vertices, obtaining $H_0$. Set
$$
 b=\min\{j:M(j)>k\},\qquad l=\log C,\qquad g=l/\log l.
$$
Safety excludes bare edges and triangles in the indicated graph. Write $\mathcal F$ for the inclusion-maximal safe sets of $H_0$ of deficit $d(T)=C-|T|<b$.

There are absolute constants $K,\lambda>0$ such that for sufficiently large $C$ the following holds. Prescribe safe sets $A_i$ of $H_0$ of deficits at most $b$, a common $Z\subseteq V(H_0)$ of size at most $b$, and integers $Kb/g\le s_i\le b$. Suppose every $T\in\mathcal F$ has some index with
$$
                 |A_i\cup T|\le C+|A_i\cap Z|-s_i .              \tag{1}
$$
Then
$$
              \boxed{\qquad \sum_i \exp(-\lambda s_i l/b)\ge1 .\qquad}   \tag{2}
$$

In particular with $Z=\varnothing$ a centre of deficit $a_i$ covers every $T$ with $|T-A_i|\le a_i-s_i$. The common deletion permits the same comparison even for shallow centres. We use the counting and decoding arguments of SharedTemplate, including the internal mixed-conflict estimate.

## 2. A variable number of blockers

For a safe set of $G$ of deficit $a\le C^{2/3}$, let $N$ count outsiders having fewer than $r$ disjoint blockers on it. A blocker is a bare neighbour singleton or the other pair of a triangle. Uniformly for $1\le r\le c_0 g$ with $c_0$ sufficiently small,
$$
             N/n\le K_0(\log l)\exp(-\delta l/r)                  \tag{3}
$$
for an absolute $\delta>0$.

We detail the parameter change in the [hard-user proof](AssignedBases.md#4-a-lower-bound-against-every-preselected-family). Each outsider requests the union of a maximal disjoint list, of size at most $2r$. Use the same sampling with
$$
                r'=\exp(\delta l/r),\qquad s'=\lceil l^4\rceil,
                \qquad B=C.
$$
The maximum weight is at most $(2r's')^{2r}\le C^{1/4}$, since its logarithm is at most $2\delta l+2r\log(2s')$. Take $\delta<1/32$ and then $c_0$ small. The conditional edge increase at a point of user weight $W$ is at most $2CW/\sqrt{s'}$. Thus final expected ordered edge weight is $O(CN)$, and expected deletions are at most
$$
                       C/r'+2rN/(C\sqrt{s'}).
$$
It is important to keep the second term proportional to $N$.

Sample the weighted outsiders with multiplier $\theta=C^{-1/4}$. As in [SharedTemplate, Section 4](SharedTemplate.md#4-supplying-all-centres-in-one-graph), if $\theta N>2C^{3/2}$, the mixed pair bound and Cauchy–Schwarz give
$$
 N\le K_3(C/g)\left(a+\lceil\sqrt C\rceil+C/r'+2rN/(C\sqrt{s'})\right).
$$
The last contribution is absorbed since $r/(g\sqrt{s'})=o(1)$. Also $C/r'\ge C^{1-\delta}$. Divide by $n=\Omega(C^2/l)$ to obtain (3). If $\theta N\le2C^{3/2}$ then $N/n=O(l C^{-1/4})$, which suffices as well.

## 3. One assignment at all prices

Suppose the sum in (2) is less than one. Use
$$
                 r_i=\lceil D b/s_i\rceil
$$
for a large absolute $D$. Choose $K$ large compared with $D$ so $r_i\le c_0g$. Choose $\lambda<\min(1/32,\delta/(2(D+1)))$. There are fewer than $C^\lambda$ indices. For any list of trimmed bases still having deficits at most $C^{2/3}$, (3) bounds the fraction of outsiders failing some required list by
$$
 K_0(\log l)\sum_i e^{-2\lambda s_i l/b}
 \le K_0(\log l)e^{-\lambda K\log l}=o(1).                         \tag{4}
$$
Members of the bases can all be excluded separately at cost $o(n)$.

Put $p=|Z|$, $H=H_0-Z$ and $B_i=A_i-Z$. Choose $p$ independent labels outside the sets, with one blocker on each $B_i$ disjoint across labels for that index. Require total incidence on the $B_i$ at most $K_4 ql$ per label, where $q$ is the number of indices. This cutoff retains at least half the graph by neighbourhood safety and double counting. For each step remove earlier blocker points on each set separately. Deficits stay at most $2b+2p$, so (4) supplies the next label even after excluding earlier closed neighbourhoods. Original blockers on surviving points persist in $H$.

Trim the union of label neighbourhoods from each $B_i$ for the site choices. Deficits are at most $2b+K_4pql<C^{2/3}$ by $b=O(\sqrt{Cl})$. Consequently (4) leaves a common pool of at least $n/2$ centres in $H$ outside the labels and sets. At each centre fix $r_i$ disjoint blockers on each trimmed set. Their union is its row.

Use a triangle-free template of order $m=M(b)$ and independence $b$. Assign rows in site order uniformly from the pool subject to disjointness from earlier adjacent rows. At most $2bC\sum_i r_i=o(n)$ choices are excluded at a step. We want each independent group of $j\ge s_i$ sites to require at least $j$ points to hit all its blockers on index $i$.

For clarity, the [record bound](SharedTemplate.md#3-a-short-certificate-for-a-common-omission-set) and [independent group count](SharedTemplate.md#2-counting-independent-site-groups) give the following upper bound on the probability of any failure at $i,j$ of
$$
  (K_5m/j)^j e^{-\gamma j^2 l/b}\,
             4^j(K_5jl/C)^{j(1-1/r_i)}.
$$
The record uses only the blockers of index $i$. The conditioning cost uses the full rows, and is already included. Since $m\le2C$, the logarithm divided by $j$ is at most
$$
              K_6\log l+l/r_i-\gamma j l/b
             \ \le\ -\gamma j l/(2b).
$$
Indeed take $D>4/\gamma$, and $K>4K_6/\gamma$ in addition to the earlier conditions. Summing costs at most $C^\lambda b\exp(-\gamma K^2 b l/(2g^2))=o(1)$ since $k\ge\sqrt C$. This gives the simultaneous assignment.

Install the [matched construction](NeighbourhoodReservations.md#2-a-finite-construction). Each chosen row lies in one old neighbourhood, adjacent rows are disjoint, and rows avoid labels and their neighbours. The graph checks and decoder in [SharedTemplate, Section 5](SharedTemplate.md#5-paying-for-small-groups-and-decoding) apply. In detail an excess decodes to a safe $U$ of $H$ with $j$ actual and $v$ additional sites, $d=C-|U|<j+v\le b$. Extend $U$ in $H_0$ to a maximal $T$. By (1) and $U\cap Z=\varnothing$, some $i$ satisfies
$$
                       |B_i-U|\le d-s_i .
$$
The additional sites cost $v$ distinct points outside the rows, so $j>s_i$. The actual sites then require $j$ further omissions on that very index. This is impossible. The output of cap at most $C$ has order $n-k+M(b)>n$, proving (2).

## 4. A single distribution testing every deletion

Take any radius-$u$ cover of $\mathcal F$ in symmetric difference with representatives $A_i\in\mathcal F$, and put $a_i=C-|A_i|$. Write $s_0=\lceil Kb/g\rceil$, $\tau=\lambda l/(2b)$, $\beta=1-e^{-\tau}$. There is a probability distribution $p$ on these representatives with
$$
 \boxed{\quad
  \tau\sum_i p_i a_i+\beta\max_{|Z|\le b}\sum_i p_i |A_i\cap Z|
     \ \le\ H(p)+\tau(u+s_0) .\quad}                              \tag{5}
$$
Here $H(p)=-\sum_i p_i\log p_i$. The maximum sums the $b$ largest vertex inclusion probabilities in this one distribution. The strength of the bound depends on both the depth and the size of the cover.

For any fixed $Z$ of size $b$ put $t_i=a_i+|A_i\cap Z|$. Then
$$
                    \sum_i e^{-\tau t_i}\ge e^{-\tau(u+s_0)} .
$$
One term suffices if some $t_i\le u+s_0$. Otherwise use (2) with $s_i=\min(b,t_i-u)$ for integral $u$. Indeed $|A_i\cup T|\le C-a_i+u$ on its ball. As $t_i\le2b$, $2s_i\ge t_i-u$. This proves the sum bound. For real radii take floors.

Extend to fractional $0\le x_v\le1$, $\sum_v x_v=b$. The function
$$
                  \sum_i e^{-\tau a_i}\prod_{v\in A_i}(1-\beta x_v)
$$
is concave along transfers between two coordinates, since only terms containing both have a quadratic coefficient and it is negative. Move to a nonincreasing endpoint until integral. Thus the function is bounded below by the same right side. Replacing each factor by $e^{-\beta x_v}$ only increases it.

Now minimize $F(x)=\sum_i\exp(-\tau a_i-\beta\sum_{v\in A_i}x_v)$ over that fractional domain. Normalize the summands at a minimizer to obtain $p_i$. The first-order inequality along every feasible segment says the minimizer maximizes $\sum_i p_i\sum_{v\in A_i}x_v$ for these fixed weights. That maximum is attained by the $b$ heaviest points. Expanding $H(p)$ gives the left side of (5) plus $\log F(x)$, proving the claim.

For example on a cover of size $P$ put $D=u+s_0+(\log P)/\tau$. The expected deficit is at most $D$ and for every region $W$ the expected overlap is at most $(\tau/\beta)D\max(1,|W|/b)$ by averaging the heaviest points. If $D=o(b)$ then for every $|W|=o(Cb/D)$ some representative has deficit at most $3D$ and overlap $o(C)$ by Markov applied to both quantities. The region may be chosen after the distribution. The distribution is supported on the specified representatives.

## 5. Separation or fresh points

Fix any integer $Kb/g\le s\le b/8$. Set $P=\lceil\exp(\lambda s l/b)\rceil$. Then either

* $\mathcal F$ has $P$ members pairwise at symmetric difference greater than $s$, or
* for every $2s/C\le\eta\le1$ and every $W\subseteq V(H_0)$ of size at most $\eta C b/(8s)$ there is $T\in\mathcal F$ with $d(T)<2s$ and $|T\cap W|<\eta C$.

Indeed, if the first fails, take a maximal separated subfamily $A_i$ of size below $P$. Its radius-$s$ balls cover. Whenever $a_i\ge2s$, every member of that ball has $|A_i\cup T|\le C-s$. If the second also fails, all shallower representatives have at least $\eta C$ points in a common $W$. Take all of $W$ if it has at most $b$ points, otherwise a uniform $b$-subset as $Z$. In the latter case the expected intersection per shallow representative is at least $8s$, and the probability of fewer than $2s$ hits is at most $e^{-s}$ by the hypergeometric lower tail. Since $P e^{-s}=o(1)$, some choice works for all. In the former case $Z=W$ works by $\eta C\ge2s$.

Thus (1) holds with $s_i=s$, contradicting (2). The conclusion is useful with fixed $\eta$, for which $\eta C\ge2s$ automatically for large $C$.

In the second case take $W$ successively to be the union of all earlier choices. This gives $\lfloor\eta b/(8s)\rfloor+1$ shallow maximal sets, each contributing more than $C-2s-\eta C$ fresh points. These choices belong to the original $H_0$. No restrictions of the residual graph are used. The argument allows the first case to persist, and does not yet exclude the second. The general comparison remains open.

[Finite checks](weighted_template.py) cover variable record sizes, the common deletion the transfer to the decoded selection and the fractional bound.
