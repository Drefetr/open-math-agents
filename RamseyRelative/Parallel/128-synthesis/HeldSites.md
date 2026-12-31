# Holding back sites at the full opening

At the full opening, the base of the [private payment bound](PrivatePayments.md) could grow like $\log C$. We remove that loss for a common family of representatives. In particular the conclusion now includes **zero deficit at $k=C$**. No preliminary deletion, separation of the representatives, or spare margin in the cover is required.

## 1. Result

Take a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failing cap, where $M$ is triangle-free Ramsey order. Delete any $\sqrt C\le k\le C$ points to form $H$. Safety excludes bare edges and triangles in the indicated graph. Write
$$
 b=\min\{s:M(s)>k\},\qquad m=M(b),\qquad l=\log C .
$$
There is an absolute $\eta>0$ such that, for large $C$, given any
$$
                  q\le \exp(\eta \sqrt l)
$$
safe sets $B_i$ of $H$ of deficits $a_i=C-|B_i|\le C^{2/3}$, there is an inclusion-maximal safe $T$ of $H$ such that
$$
                  C-|T|<b,\qquad |B_i\cup T|>C
                             \quad\text{for every }i .            \tag{1}
$$
Thus a cover at the basic threshold needs more than this many representatives. Iterating (1) gives a list of more than $\exp(\eta \sqrt l)$ selections of deficit below $b$ with every pair having union larger than $C$. At equal deficit $a$ this requires symmetric difference greater than $2a$. There is no claim that many selections must have the same deficit.

The proof will put a single triangle-free graph $Q$ of order $m$ and independence $b$ on the opening. We have $m\le k+b+1\le2C$ for large $C$ by removing a closed neighbourhood, $b=O(\sqrt{Cl})$, and $n=\Omega(C^2/l)$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex).

## 2. The common pool

Assume a cover contrary to (1). We may take $q\ge1$ by adding a representative if one is available. If there are no relevant selections, adjoining $Q$ disjointly to $H$ already works. Put
$$
               R=\lfloor A\sqrt l\rfloor,\qquad W=\bigcup_i B_i .
$$
Here $A$ is a sufficiently large absolute constant chosen in Section 5. A blocker on $B_i$ for an outsider is a bare neighbour singleton or the other two points of a triangle through it. We can take a common pool of $N=\Omega(n)$ centres outside $W$ with the following properties for every $i$.

1. Each centre has at least $R$ pairwise disjoint blockers on $B_i$ in $H$.
2. For **each** $P\subseteq B_i$, the number of pool centres that can join $B_i-P$ safely in $H$ is at most
$$
                       K(1+|P|)^3/\log(2+|P|) .                    \tag{2}
$$
3. Each centre has at most $L=K q l$ neighbours in $W$.

Indeed $B_i$ remains safe in $G$. By [WeightedTemplate, Section 2](WeightedTemplate.md#2-a-variable-number-of-blockers) the excluded fraction for the first test is at most $O(\log l)\exp(-\delta l/R)$ per representative, as $R=o(l/\log l)$. Original blockers there persist on surviving points. Choose $\eta<\delta/(2A)$. For (2) apply [PrivatePayments, Section 2](PrivatePayments.md#2-one-exceptional-set-for-all-request-lengths) in $H$, excluding at most $|B_i|+4Ca_i$ points per index. The remaining candidates for a request have independence less than $4s$ with $s=\max(1,|P|)$. Each of their induced neighbourhoods is triangle-free of order at most $M(4s)=O(s^2/\log(2+s))$, giving (2) by greedy colouring. The total excluded in these two tests is $o(n)$. Finally the total incidence on $W$ is at most $q C^2$ by neighbourhood safety. Increasing $K$ for the third test leaves the required pool.

Give the sites of $Q$ centres from this pool and rows consisting of all their neighbours in $W$. Draw in fixed order uniformly avoiding row intersections with earlier adjacent sites. This excludes at most $bLC=o(N)$ choices per draw. Thus on any $j$ specified sites joint probabilities are at most $2^j$ times those under independent uniform pool draws, by the conditional atom bound even with intervening sites. We work with independent draws until Section 5.

## 3. The search

Fix $B=B_i$. On a set of sites $J$ let $\tau(J)$ be the minimum number of points of $B$ meeting all their listed blockers, using **all** blockers on $B$. Suppose $J$ is minimal with $\tau(J)<|J|=j$. Then $j\ge R+1$, $\tau(J)=j-1$ and removing any one site preserves $\tau$. Fix an optimum $P$. Every $w\in P$ has two distinct private sites, each having a blocker meeting $P$ just at $w$. Otherwise one could remove the only such site and drop $w$.

We describe a record of the failure. A payment chooses a previously unpaid point of $P$. To finish a site, while it has a blocker still unhit by payments take the first such blocker and pay one of its points in $P$. This costs one bit per payment. A site's footprint consists of all points of its blockers. A site is touched if its footprint contains a payment. Use fixed index order for ties.

Start a group at any site and finish this root. At each subsequent stage use the following priority among unprocessed sites.

* If a touched site sees fewer than $R/2$ distinct paid points in its footprint, finish the first such site. Call this a low step.
* Otherwise, if a touched site has an unpaid point of $P$ in its footprint also in the footprint of an untouched site, take the first such touched site. Pay one such point explicitly and then finish the site. Call this a connecting step.
* Otherwise stop this stage. All touched unprocessed sites form the final part of this group.

The root and the low steps each make at least $R/2$ payments by disjointness. A connecting step making fewer than $R/2$ payments is followed immediately by a low step, because its previously untouched target is now touched and sees fewer than $R/2$ payments. Thus with $s$ payments so far in this group there are at most $4s/R$ processed sites.

Every new payment has a private site still unprocessed immediately after the paying site, since an earlier finished private site would have forced that payment. In particular the final part is nonempty. For any unpaid point of $P$ in a final footprint, both private sites are in the final part. They cannot be finished, and an untouched one would have allowed a connecting step.

On the final part draw one edge between two private sites per such unpaid point. Hold back an independent set of this graph. Finish the other final sites in index order. This pays every unpaid point in the final footprints, as at least one private site per edge was finished. The held sites therefore already have all blockers hit. No untouched site sees a new payment, by the stopping rule. Close the group.

In fact the group is all of $J$. Otherwise the $s$ payments so far cover a proper subset of size $d$, hence $s\ge d$ by minimality. The remaining $j-1-s$ points of $P$ cover the untouched sites, so $j-1-s\ge j-d$, impossible. To see that this argument precedes the choice of how many sites to hold back, first consider finishing the whole final part without holding any back. No untouched site can see a new payment in that completion either, so there were no untouched sites when the stage stopped.

Write $d=j$ for the group size. Its final part has size $f\ge d-4d/R$ and its graph has at most $d-1$ edges. By the random-order independent set bound it has an independent set of size at least $f^2/(f+2d)$. (Take vertices preceding all neighbours and apply Cauchy–Schwarz.) We can and do hold back $\lceil d(1/3-3/R)\rceil$ sites for large $C$.

## 4. Cost of one group

Fix its $d$ labelled sites. Put $p=C/N$.

**Replay.** Record the root and the roles (low, connecting, finished final, held) and the payment counts at the sites. Counts sum to at most $d-1$, so these choices and all payment bits cost at most a constant to the power $d$. For each connecting step give the index of its explicit payment among the centre's at most $L$ neighbours in $W$. This costs at most $L^{4d/R}\le K_1^d$. Here $\log L=O(\sqrt l)$ uniformly for $A\ge1$ and $\eta\le1$. For each low or connecting step name one earlier payment in its footprint by paying site and local number. There are at most $d$ choices per pointer.

These pointers recover the order without recording a permutation. Among remaining low steps with an available pointer take the first. If none is available take the first remaining connecting step with available pointer. Indeed a future low step whose pointer is available is already touched and still below the threshold by monotonicity. When no low step is eligible, a future connecting step with available pointer already has its designated target untouched and its explicit point unpaid, since these facts hold even at its later turn. The actual next step always has an available pointer. Thus the rule agrees with the original priorities. The order is determined from counts and pointers alone. Inconsistent records can be ignored. In that order the bits and explicit indices reconstruct the payments from the exposed lists, without knowing $P$. Final sites outside the held set have fixed order.

**Charges.** Leave the root free. Each low or connecting site must see its specified point, at probability at most $p$, hence costs at most $dp$ including its pointer. Every finished final site sees at least $R/2$ of at most $d$ payments already exposed at the end of the first stage, at cost at most $2dp/R$ by expected incidence. Each held site can join $B$ after the particular payments of the group. By (2) this costs at most
$$
                       K d^3/(N\log(2+d)).
$$
Use one held site to pay also for the free root. Its cost is at most $K' d(dp)^2$ since $N\le C(C+1)$ by greedy colouring. The factor $d$ is absorbed in a constant to the power $d$. For every other held site we may use the better of the incidence and fixed-request charges. These estimates multiply for a fixed record because draws are independent and every required test is determined before drawing the site being tested.

Thus the group probability is bounded by
$$
 (K_2 dp)^d R^{-d+4d/R+2}
      \min\left(1,\frac{K_2 R d^2}{C\log(2+d)}\right)^{d(1/3-3/R)-1}.    \tag{3}
$$
This is a bound on the existence of a record, including the choices of roles. It does not condition on an optimally chosen payment set.

## 5. Summing at both scales

Write $t=\log l$. By [SharedTemplate, Section 2](SharedTemplate.md#2-counting-independent-site-groups) there are at most $(K_3m/d)^d\exp(-\gamma d^2 l/b)$ independent groups of size $d$. Include the $2^d$ comparison for the actual assignment. With $mp=O(l)$ and $d>R$, the bound (3) summed over independent groups at a given size and index is at most
$$
 \left[
  K_4\frac{l}{R} e^{-\gamma d l/b}
  \min\left(1,\frac{K_2 R d^2}{C\log(2+d)}\right)^{1/3-4/R}
 \right]^d .                                                      \tag{4}
$$
Here $R^{4/R+2/d}$ is bounded. All constants in (4) are independent of fixed $A$ for sufficiently large $C$.

Keep the exponential saving and the fixed-request saving together. Set $y=d l/b$. For $d\ge C^{1/8}$ the fraction inside the minimum is at most $K_5 R y^2/l^2$, using $b^2=O(Cl)$ and $\log(2+d)\ge l/8$. For smaller $d$ it is at most $K_2 R C^{-3/4}$. Thus in both cases we may replace the minimum by
$$
                             K_6 R(1+y)^2/l^2 .
$$
Raising this upper bound to $-4/R$ costs at most $1+o(1)$ since it is at least $K_6 R/l^2$ and $t/R=o(1)$. Hence the base in (4) is at most
$$
     K_7 \frac{l}{R}\left(\frac{R(1+y)^2}{l^2}\right)^{1/3} e^{-\gamma y}
                 \le K_8 \left(\frac{l}{R^2}\right)^{1/3}
$$
by boundedness of $(1+y)^{2/3}e^{-\gamma y}$ on $y\ge0$. Choose $A$ large enough that this is at most $1/2$, then take $\eta$ small enough also to have $\eta<A(\log 2)/2$. The sum from $R+1$ onward is $O(2^{-R})=o(1/q)$. Hence a single assignment has no independent failing group on any index.

Install it as in [PrivatePayments, Section 4](PrivatePayments.md#4-avoiding-the-failures-simultaneously). Each row lies in one neighbourhood, adjacent rows are disjoint, old bare edges and template edges stay bare, and all blocker tests hold in the four-clique-free output. A safe excess would give old part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to a maximal $T$ in $H$. Under the contrary cover some $B_i$ has $|B_i\cup T|\le C$. Then $B_i-U$ hits all blockers on $J$ and has size at most $C-|U|$, a contradiction. This would gain $m-k>0$ vertices at the original cap, proving (1).

The proof still allows a larger family escaping every proposed cover. In particular it does not bound the number of maximal selections from above. The general comparison remains open. [Finite checks](held_sites.py) exercise the search, the two-private-site rule and replay.
