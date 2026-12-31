# A recovery test with a tunable depth ceiling

[IntrinsicLayers](IntrinsicLayers.md) produces shallow regional families. Their label counts need not pay the depth. Here we instead attempt an order gain. We put a triangle-free graph on the new sites to impose a ceiling on the depths that matter. Its edges can interfere with the old contacts. A failed installation must pay in one of two measurable trace families, including the contacts actually shared along template edges.

## 1. Finite test

Let $R$ be a four-clique-free remainder of order $n-k$, of safe rank at most $C-a$, with $a\ge1$. Safety excludes triangles and edges without a tip in the graph being used. Fix a region $V$ of $N$ vertices in $R$. Write $P=N_R(V)$ for the union of their open neighbourhoods, allowing overlap with $V$. Every degree is at most $C$ by neighbourhood safety.

Use a triangle-free template $Q$ of order $m>k$, independence number at most $b$ and maximum degree at most $\Delta$. If $a\ge b$, disjoint union pays. Otherwise set
$$
 r=a+1,\qquad \mu=m(C+1)/N,\qquad \nu=m\Delta C^3/N^2.
$$
Choose a positive integer $L$. Put
$$
 u=\lceil r/(2(L+1))\rceil,\quad
 v=\lceil u/2\rceil,\quad w=\lceil r/4\rceil.
$$
For each safe $U$ in $R$ of depth $C-|U|<b$ take an inclusion-maximal safe extension. We may also extend in a larger frozen graph after adjoining a seed as in Section 4. Let $\mathcal T$ include all such maximal extensions. It suffices that every shallow safe set has some extension on the list.

Cover the traces of $\mathcal T$ on $V$ by $F$ symmetric-difference balls of radius $\lfloor u/2\rfloor$, and on $P$ by $G$ balls of radius $\lfloor r/(4L)\rfloor$. Centres are traces of members of $\mathcal T$, each of size at most $C$.

**Order gain criterion.** There is a four-clique-free graph of order $n-k+m$ at cap $C$ if
$$
 |R|(e\mu/L)^L+
 F(e\mu/v)^v+
 G(e\nu/w)^{w/(\Delta+1)}<1.                                  \tag{1}
$$
Here $|R|$ counts vertices. The last term is zero for an edgeless template. For a maximum-order input (1) must fail. The two covers need not use the same representatives.

## 2. One installation

Independently assign to each site $i$ a uniform label $y_i\in V$, with replacement. Start its row at $N_R(y_i)$. Remove from this row every point also in the starting row of **any** template neighbour. Use the resulting row for the contacts of $i$, retaining all template edges.

Adjacent sites have disjoint rows, so their edges are bare. Each row is triangle-free and all internal edges already have the label as a tip. Thus old bare edges remain bare and no four-clique is created. Any excess trims to an old safe set $U$ of depth $d$ and $d+1$ independent sites, with $a\le d<b$.

Call the sample regular when every closed old neighbourhood contains at most $L$ sampled labels, counting repetitions at distinct sites. For each vertex the count is binomial of mean at most $\mu$. Counting $L$-subsets of trials and taking a union bound costs at most the first term of (1).

For a selected site call its label available if $U\cup\{y_i\}$ is safe in $R$, including the case $y_i\in U$. Otherwise call it blocked.

**Available case.** If at least half the selected sites have available labels, on a regular sample extract at least $u$ sites with distinct pairwise nonadjacent labels. A chosen site rules out at most $L$ sites including repetitions of its label. All extracted labels join $U$ simultaneously since a conflict with two distinct added labels requires adjacency. The enlarged set is still shallow, hence some maximal extension on the list contains at least $u$ distinct sampled labels. A representative on $V$ contains at least $v$ of them. Its sample count has mean at most $\mu$, giving the second term of (1).

**Blocked case.** Otherwise more than half the selected sites are blocked. For each, a blocker in $U$ is either an originally bare neighbour or a pair completing a triangle with the label. If all its points were kept in the row, the site could not occur. Indeed a kept bare neighbour is isolated in the row and no adjacent site shares it. A kept pair gives a triangle. Thus some blocker point $x\in U$ was removed, with
$$
             x\in N_R(y_i)\cap N_R(y_j),\qquad ij\in E(Q).         \tag{2}
$$
This uses one actual old selection. Extend $U$ on the list. Replacing its trace on $P$ by its representative loses at most $L\lfloor r/(4L)\rfloor$ of the witnessing sites by regularity. So at least $w$ sites have a collision (2) on the representative.

## 3. Dependence of collisions

For a fixed representative $T\subseteq P$, let $Z_i$ indicate a collision on $T$ with any neighbour of $i$. For each edge and each $x\in T$ the probability both labels see $x$ is at most $(C/N)^2$. Thus $\sum_i\mathbb E Z_i\le\nu$. One sampled label affects at most $\Delta+1$ indicators. For $p=\Delta+1$ and $\lambda>0$,
$$
 \mathbb E\exp(\lambda\sum_i Z_i/p)
 \le\prod_i(\mathbb E\exp(\lambda Z_i))^{1/p}
 \le\exp(\nu(e^\lambda-1)/p).
$$
For the first inequality integrate one independent label at a time. Apply Hölder to the at most $p$ factors depending on it with exponent $p$, padding with ones. Replace each affected factor by its conditional $p$-norm. Iteration gives the displayed product since successive $p$-norms integrate the same power. Taking $e^\lambda=w/\nu$ when $w>\nu>0$ gives the last probability in (1). For $w\le\nu$ that bound is trivial. This completes the proof.

## 4. Conditional application and the depth tradeoff

Use [ConditionalDepth](ConditionalDepth.md) in one maximum-order graph. Delete $Y$, freeze the graph $H$, prescribe a safe $X$, and charge $D$ for reuse. Clear $D,X,N_H(X)$ from $H$ to get $R$, with $k=n-|R|$. Put $V=W\cap V(R)$ for a prescribed region $|W|\ge\eta n$. Every safe selection in $R$ can take $X$ in $H$. Extend there to an inclusion-maximal safe $T$. Its depth
$$
               t(T)=C-|T-(D\cup X)|
$$
is at most the starting depth. Thus (1) applies with $a$ the minimum conditional depth and with all the maximal extensions through $X$ of depth below $b$. Both trace regions lie in the cleared remainder.

Suppose $k\le C(\log C)^A$ for fixed $A\ge0$ and $a\ge C^\zeta$ for fixed $0<\zeta<1/2$. Choose
$$
     0<\gamma<\zeta,\quad \Delta=\lfloor C^\gamma\rfloor,\quad
     m=\lceil C(\log C)^A\rceil+1.
$$
Use disjoint triangle-free extremizers of independence number $\Delta$, truncating the last to the required order. Their degrees are at most $\Delta$ by neighbourhood independence. With $M$ the triangle-free Ramsey order, we may use
$$
     b=\Delta\lceil m/M(\Delta)\rceil
       =O(C^{1-\gamma}(\log C)^{A+1}).
$$
This uses the [classical Ramsey lower bound](https://arxiv.org/abs/1302.6279), also giving $N=\Omega(C^2/\log C)$. Now $\mu=O((\log C)^{A+1})$, $\nu=O(\Delta(\log C)^{A+2})$. Take $L=\lceil c_0(\log C)^{A+1}\rceil$ for a sufficiently large constant. Since $n\le C(C+1)$ by greedy independence, the first term tends to zero. Both $v/\mu$ and $w/\nu$ are polynomially large.

**Conclusion.** At some one depth $a\le t<b$ at least one of the following holds for inclusion-maximal selections through $X$.

* On $V$ there are $\exp(\Omega(a\log C/L))$ traces separated by $\Omega(a/L)$.
* On $P$ there are $\exp(\Omega(a\log C/\Delta))$ traces separated by $\Omega(a/L)$.

Indeed take maximal separated lists at each depth as covers at the stated radii. The factor of at most $C+1$ for the number of depths is absorbed by either exponential. In the second case one can restrict the list **before packing** to extensions of actual blocked witnesses from regular samples. For each such witness at least $r/2$ sites have collisions on its old part. For the first case one may likewise keep only extensions of the enlarged sets in Section 2. These restrictions are taken over all assignments, so the representatives in the probability calculation are fixed before sampling.

For example when $a=C^{1/2+o(1)}$, any fixed positive loss in the exponent above $1/2$ is possible for the ceiling. The second list may be much smaller and lives in the open neighbourhood of the target region. The result does not place either list at depth comparable to $a$ uniformly. The exact finite test can replace $C^3$ in $\nu$ by the maximum of
$$
                \sum_{x\in T}|N_R(x)\cap V|^2
$$
over the contact representatives, simply using the individual probabilities in Section 3.

One can also choose $\Delta$ directly from the depth. With the same polynomial lower bound on $a$ take
$$
          \Delta=\left\lfloor a/(\log C)^{A+4}\right\rfloor.
$$
Here $\Delta^2=o(m)$ since $M(a)\le k$ by disjoint union and the Ramsey lower bound. Thus $b=O(C(\log C)^{2A+5}/a)$. Now $w/\nu=\Omega((\log C)^2)$, so the second log count becomes $\Omega((\log C)^{A+4}\log\log C)$, still enough to filter by depth. The first bound is unchanged. This gives a square-root ceiling up to logarithms whenever $a$ itself is square-root up to logarithms.

## 5. Paying once for whole layers

Fix any $B\subseteq V(R)$ before sampling, for instance the union of bases from [IntrinsicLayers](IntrinsicLayers.md). Delete every site whose label lies in $B$ or which participates in a collision (2) anywhere on $B$. The expected payment is at most
$$
       \pi=m|B\cap V|/N+
             \frac{m\Delta}{N^2}\sum_{x\in B}|N_R(x)\cap V|^2 .
$$
For the gain test add $\pi/(m-k)$ to (1), replacing both trace regions by $V-B,P-B$. The resulting output has order at least $n+1$. Indeed Markov's inequality pays for the event that at least $m-k$ sites are removed. All remaining excesses are safe in the full installation by monotonicity under induced deletion. Use the original rows without restoring any contacts. All extracted labels and all collision points witnessing a blocked site must now lie outside $B$. This remains true when the other site responsible for a lost contact was itself removed.

In Section 4 double $m$ and recompute $b$. The same exponential alternative holds outside **any prescribed** $B$ of size
$$
                  o\left(C^2/(\Delta\log^2 C)\right),
$$
since then $\pi=o(m)$. This includes the union of $h=o(C/(\Delta\log^2 C))$ entire bases of size at most $C$. The first trace family can still be explained by ordinary exchanges. But a blocked witness now requires at least $r/(2L)$ distinct points outside the entire union in its old part, all involved in collisions for the same assignment.

One can further prescribe any common deletion of at most $\lfloor(m-k)/3\rfloor$ old vertices **after** seeing a regular sample with payment below $(m-k)/3$. At maximum order some excess still survives intrinsically. The extracted labels need not avoid the deleted vertices, since a site can retain the name of a deleted point. The collision points belong to the surviving old part and necessarily avoid the deletion. Thus if no available-case excess exists after the site payment, the sets of actual collision points of blocked excesses in the paid graph have transversal number greater than $\lfloor(m-k)/3\rfloor$. This uses no re-sampling or common choice of extensions.

## 6. Remaining limitation

An exponential number of regional traces alone does not certify either failure mechanism. For the blocked event there is a further simultaneous test. If $q$ actual old witnesses $U_i$ with at least $w$ colliding sites each are pairwise disjoint in one regular assignment, the total number of distinct collision points is at least $qw/L$. More generally if each point occurs at most $f$ times the lower bound is $qw/(Lf)$. For the [intrinsic layers](IntrinsicLayers.md), if a witness has at most $e$ points outside its layer's disjoint base, at least $(w-Le)_+/L$ distinct collision points are forced on that base. This bound can vanish at the current layer costs. Moreover failure for one assignment does not force a blocked witness on every base. The missing implication is to control the two kinds of witnesses at once. The large families already constructed need not consist of witnesses against this installation.

[Checks](template_ceiling.py) test actual outputs, simultaneous availability, lost contacts and the dependence bound. This is a symbolic recovery criterion and conditional alternative.
