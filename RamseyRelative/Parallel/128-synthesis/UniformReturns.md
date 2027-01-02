# A single deletion for all mixed selections

The small-flow deletion in [AllBlockers](AllBlockers.md) was regional. We can make it global at a lower assignment target. Cap the number of old partners per label. At a stall this bounds the multiplicity of a lost edge. At termination it lets us pay for the partner lists of a random sample **large enough to control all surviving selections simultaneously**.

Consequently the fully disjoint outcome below is compulsory at a least failure. No hypothesis about simultaneous tip availability remains.

## 1. Result

Let $G$ be four-clique-free at safe cap $C$ of order $n>M(C)$ at a least failing cap. Here $M(k)$ is triangle-free Ramsey order at independence at most $k$. Safety forbids triangles and bare edges. Write $l=\log C$. In any region of at least $\delta n$ vertices for fixed $\delta>0$ there is an independent opening $W$ of size $16j$ with active subset $P$. Outside $W$ there are disjoint selections of size $C-j+1$, intrinsically safe in $G-W$. The following table gives orders of magnitude for large $C$.

| Input | $j$ | active pivots | selections | records per pivot and per selection |
|---|---:|---:|---:|---:|
| Greedy independence | $C/l$ | $C/l^3$ | $C/l^3$ | $\sqrt C/l^{5/2}$ |
| [Davies et al. estimate used here](LinearFrequencies.md#1-the-theorem) | $C$ | $C/l$ | $C/l$ | $\sqrt{C/l}$ |

The last column gives lower bounds up to constants. There is at most one record per pivot and selection. It specifies an original bare neighbour in that selection, or two selection points forming an original triangle with the pivot and an extra tip of their edge outside $W$ and outside all retained selections. **All these exterior supports are pairwise disjoint**, including across different uses of one pivot.

The second line gives $\Omega((C/\log C)^{3/2})$ records and is conditional on the cited preprint input. Both lines use classical [Ramsey growth](RankLoss.md). This is a packing theorem. It does not show that having such a packing contradicts the cap.

## 2. A global return test

Here is the finite principle. Search in an induced graph $H$ outside a candidate set $A$ of size $a$. For each $x\in A$ fix a list $Z_x$ of at most $L$ points. For an intrinsic $(C-j+1)$-set $T$ of $H$ put $x\in F(T)$ if either

* an original bare neighbour of $x$ lies in $T$, or
* some edge of $T$ tipped by $x$ has a tip in $H$ outside $Z_x$.

All references to live support here use $H$. If $S\subseteq A$ has the property that $S-F(T)$ contains an independent $j$-set for every such $T$, then
$$
            s\left(H-\bigcup_{x\in S} Z_x\right)\le C-j .          \tag{1}
$$
Indeed any surviving intrinsic selection of the indicated size is still intrinsic in $H$. For every one of those $j$ labels it avoids the original bare contacts. A selected opposite pair at that label would require a tip surviving in the smaller graph, impossible since every tip in $H$ was on its list. Thus the independent $j$ labels all return simultaneously in $G$, exceeding $C$. The returned labels can depend on the selection. The deletion cannot.

Here and below $s$ denotes intrinsic safe rank. In particular the test uses **all** qualifying selections of a single graph. No partition of the tested selection into earlier rounds is involved.

### Paying for a uniform sample

At a least failure $n=\Theta(C^2/l)$, $\Delta(G)\le C$ and $B_j=n-M(C-j)>M(j)$ by [the order bounds](BankReturns.md). Choose $A$ in the specified region as in [LatePivots §4](LatePivots.md#4-paying-for-the-candidates). With $\rho=\gamma/l^2$ in the first line and $\rho=\gamma$ in the second, we have
$$
  \delta\rho n/2\le a\le 2\rho n,\qquad \Delta(G[A])\le 2\rho C .
$$
These follow by independent sampling and binomial concentration. Take $j$ a small fixed multiple of the table entry rounded down, then choose $\gamma>0$ small enough that $a\le M(j)/16$. Every quarter of $A$ contains an independent $16j$-set by greedy selection or the stated independence estimate.

Suppose every $F(T)$ has size less than $a/4$. Choose $S$ uniformly of size $b=\lceil C^{5/4}\rceil$ from $A$. With probability tending to one $|S-F(T)|\ge b/2$ for **all** $T$. Indeed the hypergeometric upper tail for a fixed $T$ is at most $\exp(-b/8)$ by Hoeffding's inequality, and there are at most $n^C$ sets to check. Also $G[S]$ has at most $K_\delta b^2 C/n$ edges with probability at least $3/4$ by expectation and Markov's inequality, for a constant independent of $\gamma$. Every half of this sample has average degree $O_\delta(bC/n)$. Greedy independence (or first removing the higher degree half) gives $\Omega_\delta(n/C)$ independent labels. With the Davies et al. estimate we get $\Omega_\delta((n/C)\log(bC/n))=\Omega_\delta(C)$ since $bC/n$ grows polynomially. These requirements can be imposed when first choosing the constant in $j$.

Fix such an $S$. Formula (1) now gives a global cap drop costing at most $bL$ additional points. For $L=O(\sqrt C)$ this is $o(M(j))$ in both lines. Hence in **every** search remainder with fewer than $M(j)/2$ paid vertices, for **every** such list system, some intrinsic $T$ has $|F(T)|\ge a/4$. Otherwise (1) leaves more than $M(C-j)$ vertices, contradicting smaller-cap comparison. The sample may be chosen after the entire search history has been fixed.

## 3. Committing records or retiring options

Take
$$
 R=\left\lfloor M(j)/(16C)\right\rfloor,\qquad
 L=\left\lfloor \tfrac18\sqrt{M(j)R/n}\right\rfloor,\qquad
 m=\left\lceil aL/(32R)\right\rceil .
$$
Here $a/C=\Theta(R)$, $L$ grows as in the last column and $L=o(R)$. In particular $m\le aL/(16R)$ eventually.

Start with $H=G-A$. The lists $Z_x$ record all extra tips already assigned to $x$. Commit at most $L$ records per label in total, including bare records. A tip can be used at most $C$ times in total. Exclude from search the set $D$ of vertices with at least $C/2$ committed uses as extra tips. They may still be assigned up to capacity. Until $R$ successes, at most $Rm/L\le a/16$ labels have reached quota and $|D|\le 2Rm/C=o(a)$.

Choose a $T$ given by §2. Greedily assign at most one record per unfilled label against $T$, using any bare option or any other original tip not previously used by this label and with spare capacity. **Allow tips in $A$** or earlier selections, even though the test defining $F(T)$ only counted live tips. At $m$ assignments commit them all, delete $T$ from search, update $D$ and continue.

If stuck earlier, let $D_T$ be the tips outside $D$ filled in this tentative step. Then $|D_T|\le2m/C$. Among $F(T)$ drop quota-full labels, tentatively assigned labels, $D$ and $D_T$. At least $a/8$ remain for large $C$. None has a bare option. For each remaining $x$ pick one opposite edge witnessing freshness. All its search tips outside $Z_x$ lie in $D_T$, with at least one such tip.

**Important distinction.** Deleting $D_T$ alone need not make that edge bare. A tip on $Z_x$ could survive. We must account for this before charging the stall.

Cancel the tentative assignments and delete $D_T\cap V(H)$ from search. Charge the **incidence** $(x,e)$ of each remaining label with its chosen edge. This incidence cannot recur since all future search tips of $e$ lie in the current $Z_x$ and these lists only grow.

Consider the **first** stall charging a given edge $e$ and any one of its charging labels $x$. Every label $y$ charging $e$ now or later is outside the current $D$ by monotonicity. Since $y$ tips $e$, maximality at this first stall forces
$$
                   y\in\{x\}\cup Z_x\cup D_T .
$$
Otherwise $x$ could have used $y$ itself, even if $y$ was already assigned as a label. Label roles and tip capacities are separate. Thus at most $1+L+2m/C\le3L$ incidences can ever be charged on $e$, since $a/(RC)\le2$ eventually. Temporary saturation is accounted for even though those assignments were cancelled.

There are at most $3L(nC/2)/(a/8)$ stalls. Their total cost is at most
$$
              (12LnC/a)(2m/C)\le \tfrac32 nL^2/R<M(j)/16 .
$$
Including $A$, at most $RC$ committed selection points, and $2Rm/C=o(M(j))$ retired search points, the price stays below $M(j)/2$. Thus §2 supplies another selection whenever needed. There can be only finitely many stalls, so all $R$ successes occur.

## 4. One simultaneous rounding

There are now $Rm$ records. A vertex appears as endpoint in at most $C$ of them, since the selections are disjoint and its labels in that selection are distinct neighbours. As tip it occurs at most $C$ times. Retain rounds independently with probability $1/2$, dropping records whose tips lie in other retained selections. Such a tip cannot lie in its own selection. Keep an outcome with at least $Rm/4$ records. No two surviving records at one label can meet, by the private lists.

Sample labels with probability $p=1/(1000C)$. Keep a record if its label is sampled, has no sampled neighbour, its extra tip if present is unsampled, and no different sampled label has a surviving record meeting its exterior support. Conditional on its label this forbids at most $C+1+6C$ other labels. The expected number kept exceeds $pRm/5$. Outcomes with more than $4pa$ sampled labels contribute $o(pRm)$ since a sample of size $k$ gives at most $kL$ records, $Rm\ge aL/32$, and the size-weighted binomial tail is $o(pa)$. Fix at most $4pa$ sampled labels giving at least $paL/200$ records.

Repeatedly remove labels with fewer than $L/4000$ records and rounds with fewer than $paL/(4000R)$. This costs at most $5paL/4000$, leaving $\Omega(paL)$ records. There must be $\Omega(pa)$ labels by the quota. To see that there are also $\Omega(R)$ rounds, enforce one more condition in the sampling step. In each round at most $m$ distinct labels occur, so the probability of sampling more than $4pm$ of them is $\exp(-\Omega(pm))$ by binomial concentration. Since $pm=\Theta(L)$ grows polynomially, even multiplying by $R$ and the crude upper bound $Rm$ on lost records gives $o(pRm)$. Thus the fixed outcome can be chosen with every round of size at most $4pm=O(L)$. This proves the two-sided bounds.

The active labels are independent. Excluding their closed neighbourhoods and all their assigned tips costs at most $4pa(C+1+L)<a/4$ points. Extend them inside $A$ to $16j$ independent labels by the quarter-set property, since $4pa=o(j)$. Every retained selection stays intrinsically safe in $G-W$ by restoration. This proves §1.

## 5. Scope

A failure to find enough fresh options would have supplied an actual smaller-cap graph by (1). The argument forces the other outcome in a least failure. The records witness obstruction to returns and do not themselves supply a cap-preserving wiring. In particular the unexamined selections in the earlier regional argument are handled by the uniform sample **at a stall**, not by asserting that the final committed records cover every near-maximum.

The [checks](uniform_returns.py) exercise the uniform implication, the need to charge incidences even on surviving edges, and the first-charge rule with temporary capacities.
