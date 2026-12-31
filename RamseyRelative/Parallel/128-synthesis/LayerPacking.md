# Packing private exchanges on a prescribed family of disjoint bases

[PrivateExchanges](PrivateExchanges.md) chose a new base after each batch. Here we choose all bases first. Even at **constant load per base point**, the same fixed family can support private batches covering almost the entire exterior, with any prescribed small constant exceptional fraction. With unit load, a large failure forces saturation throughout the family. Unlike a projection onto one endpoint, the load counts both points of every triangle blocker.

The key is to leave the assignment open until a whole exterior conflict can be packed. The proof combines the insertion inequality of [BlockLoads](BlockLoads.md) with a weighted bound on previously used edges. We give a version independent of the external independence preprint as well.

## 1. A finite obstruction

Work at the least failing safe cap $C$, with $G$ four-clique-free, $n>M(C)$, where $M$ is triangle-free Ramsey order. Freeze the bare edges and triangles of $G$ as conflicts. Neighbourhoods are safe, so degrees are at most $C$. Write $l=\log C$, $g=l/\log l$. As in [ExteriorPacking](ExteriorPacking.md), $n=\Theta(C^2/l)$. All asymptotic statements are for sufficiently large $C$.

Choose disjoint safe sets $T_1,\ldots,T_m$ of size at most $C$, $Z=\bigcup T_i$, and any $X\subseteq V(G)-Z$. Suppose the frozen rank on $X\cup T_i$ is at most $|T_i|+a_i$ for each $i$, $a_i\ge0$. In particular successive maximum sets in the remaining vertices give $a_i=0$. Let $\beta>0$ satisfy $\alpha(G[Y])\ge\beta |Y|$ for every $Y\subseteq X$.

A record at layer $i$ is an exterior conflict $P\subseteq X$ with one blocker $B_x\subseteq T_i$ for each $x\in P$, meaning $\{x\}\cup B_x$ is a conflict. Require that $x$ misses every other member's blocker. In particular these blockers are disjoint. The footprint of the record is $N_G(P)\cap T_i$.

* Each batch has $w$ records on one layer. Their exterior cliques are disjoint and mutually anticomplete and their footprints are disjoint. Each exterior vertex used there has at most $D$ neighbours in that layer.
* Over the entire packing each $x$ occurs at most once per layer and at most $b$ times, $1\le b\le m$. No exterior edge of any clique repeats. Every point of $Z$ occurs in at most $R$ blockers, $R\ge1$.

Take $D=\lceil l^2\rceil$ and $1\le w\le C/l^4$. Let $A$ count exterior occurrences in any inclusion-maximal packing of whole batches, $Y$ the points of $X$ below quota $b$, and $Q_i$ the points in $T_i$ at load $R$. Put $Y_i=\{x\in Y:x\text{ has not used layer }i\}$. There is an absolute $K$ such that with
$$
             L=K(C^2/l^2+Cb/g)
$$
we have simultaneously
$$
 \boxed{\begin{aligned}
  \beta(|Y_i|-L)_+ &\le a_i+|Q_i|,\\
  (m-b+1)|Y| &\le \sum_i |Y_i|
       \le mL+\frac{\sum_i a_i+2A/R}{\beta}.
 \end{aligned}}                                                     \tag{1}
$$
In fact $b|X|-A\le\sum_i |Y_i|$. For $b=m$ this is equality. All inequalities hold for the same packing. There is no demand that unordered terminal pairs of paths be distinct.

## 2. Why spent exterior edges are cheap

On one layer, suppose each of $N$ candidates with at most $D$ layer contacts has any one prescribed blocker. Forbid a graph $E$ of earlier exterior edges of maximum degree at most $2b$. If there is no private record avoiding $E$ entirely, then
$$
                  N=O(C^{7/4}+C^2/l^2+Cb/g).                       \tag{2}
$$

For each layer point take its candidate neighbours as users and those naming it in their blocker as active users. Cover every edge between users with at least one active end. A conflict with no covered edge is private, since an adjacency to another member's blocker covers their edge. Thus the covered edges together with $E$ hit every conflict.

Apply the finite weight updates of [SharedHistory, Sections 2–3](SharedHistory.md#2-finite-setup) with active membership two, total membership $D$ and $s=\lceil l^2\rceil$. Each user set is triangle-free of size at most $C$. Weights have mean one and maximum at most $e(2D(s+1+\lceil8\log C\rceil))^2=O(l^8)$. The expected sum of products over covered edges is at most $8e^2 CN/s$. Crucially, **every host edge stays fresh** in that argument. No earlier independent class can contain both ends. Thus even for spent edges sharing many users the expected product is at most $e$ per edge. Their total expected bill is at most $ebN$.

Given the weights sample independently with probabilities $\rho w_x$, $\rho=C^{-1/4}$. The sample order $V$ has mean $\rho N$, and the induced union of the two edge lists has expected size $O(\rho^2 N(C/s+b))$. Its independence number is at most $C$ by conflict coverage. When $V\ge C^{3/2}$ the pair-list case of [MixedConflicts](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) gives at least $c g V^2/C$ edges. By the second moment inequality
$$
           c g(\rho N-C^{3/2})_+^2/C
                   \le O(\rho^2 N(C/s+b)).
$$
This implies (2). The logarithmic gain here allows even $b$ comparable with $n/C$.

## 3. From a failed batch to simultaneous saturation

On layer $i$ let $H_i$ consist of those $x\in Y_i$ with no blocker avoiding $Q_i$. An independent subset of $H_i$ fits beside $T_i-Q_i$. Thus $\beta |H_i|\le a_i+|Q_i|$. Among the others discard candidates with more than $D$ contacts in the layer, costing at most $C^2/D$. Give each survivor an arbitrary blocker avoiding $Q_i$.

Greedily form a batch using (2) on remaining candidates with the already spent exterior edges forbidden. Their maximum degree is at most $2b$. After each record discard its exterior closed neighbourhood and all candidates seeing any point of its footprint, costing at most $3(C+1)+3DC$. This ensures both anticompleteness and disjoint footprints, so no free point needs two units of capacity in the new batch. The total discard is $O(C^2/l^2)$. If $|Y_i-H_i|>L$ the full batch exists, contradicting maximality. Summing and using $R\sum_i|Q_i|\le2A$ proves (1).

There is also a test for **internal edge reuse alone**. Instead of point loads, bound occurrences of each internal edge by $R$, leaving singleton blockers free. Let $F_i$ be the saturated edge graph on $T_i$. In (1) replace $|Q_i|$ by the vertex cover number $\tau(F_i)$ and $2A/R$ by $A/R$. Indeed a blocked candidate has no singleton and all its blockers are edges of $F_i$, so any such cover permits independent insertion. Free blockers cannot collide within the new batch. In particular each layer contains a matching of at least
$$
               \tfrac12\big(\beta(|Y_i|-L)_+-a_i\big)_+
$$
saturated internal edges, using endpoints of a maximal matching as a cover. Each edge has $R$ distinct actual assigned tips, independent by four-clique-freeness. On one layer even the tip lists of different edges are disjoint by the occurrence rule. At $R=1$ every certificate edge in the entire packing is distinct, since crossing edges have a unique exterior endpoint and layer and the roles $X,Z$ are fixed.

## 4. How many bases and how much reuse?

Fix $0<\delta<1/2$. Take $m=\lfloor\kappa n/C\rfloor$ successive frozen maxima with $\kappa>0$ sufficiently small depending on $\delta$. They all have size at least $(1-\delta)C$. Indeed $mC<M(\lfloor\delta C\rfloor)$ by Ramsey growth, and disjoint union gives $n-mC>M(C-\lfloor\delta C\rfloor)$. Smaller-cap comparison in every remainder gives the claim since intrinsic safe sets stay frozen-safe. Take the full exterior $X$, so $|X|\ge(1-\kappa)n$.

By [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) applied to each induced subgraph one may use $\beta=c l/C$ for an absolute $c>0$. Hence $\beta m=\Omega_\delta(1)$ and $L=o(n)$ uniformly for $b\le m$.

* For $1\le b\le m/2$, $R=\lceil K_{\delta,\eta} b\rceil$ gives $|Y|\le\eta n$ for any fixed $\eta>0$ by (1) and $A\le bn$. In particular one occurrence per outsider needs only constant load up to the stated exceptions. The constant can depend on how close the bases must be to maxima.
* For $b=m$, $R=\lceil K_{\delta,\eta}m\rceil$ gives $A\ge m(|X|-\eta n)$. Thus we can fill almost the entire table of outsider and layer pairs with distinct exterior clique edges and distinct crossing contacts.
* For $R=b=1$ the point version gives $A\ge \beta m(|X|-L)/(2+\beta m)=\Omega_\delta(n)$. Here all record supports are vertex-disjoint. The edge version gives the stronger denominator $1+\beta m$ with disjoint certificate edges. In the point version $\Omega_\delta(m)$ layers carry $\Omega_\delta(C)$ occurrences each since no layer carries more than $C$.

For a single prescribed maximum the same proof with $b=m=1$ gives $|Y|\le L+2n/(\beta R)$, hence load $O_\eta(n/C)$ suffices. The balanced assignment ingredient alone is already implicit in BlockLoads. The new conclusion retains actual private cliques, batches and spent-edge exclusions.

**Without the preprint.** One may take $\beta=c g/C$ by MixedConflicts. For nonempty $Y$ take disjoint copies of $G[Y]$ until their total order $N$ first reaches $C^2$. Thus $N\le 2C^2$ for large $C$. If their independence ratio were below $cg/C$, apply the pair bound at cap $a=\lceil cgN/C\rceil$. We have $N\ge a^{3/2}$ and $\log a/\log\log a\sim g$. The resulting lower bound $\Omega(gN^2/a)$ exceeds $CN/2$ for sufficiently small $c$, impossible. This proves the uniform estimate. Thus multiplying the two sufficient loads by $O(\log\log C)$ suffices without that external input, and the unit point load gives $\Omega_\delta(n/\log\log C)$ occurrences.

## 5. What the fixed bases actually support

On any one batch and any subcollection of $q$ records, trim the prescribed $T_i$ by removing their footprints except for the assigned blockers. This costs at most $3Dq$ points. Insert any proper subset of each participating exterior conflict, dropping one arbitrary point from the corresponding blocker per insertion. All choices are safe and equal in size. Indeed only the assigned blocker can now interact with each inserted point inside the trimmed base, and its conflict has been broken. Different exterior cliques are anticomplete. In particular $3^w$ choices coexist on one trimming of deficit at most $C-|T_i|+3Dw$.

This permits different trimmings of the same prescribed layer between batches. Neither their union nor simultaneous exchanges across those trimmings are asserted safe. The saturation inequalities still allow a positive fraction of outsiders to miss unit-load packing. They do not give an order gain. [Checks](layer_packing.py) exercise both capacity conventions and simultaneous exchanges. This is a paper proof.
