# Regional families under intrinsic deletion

[RegionalLayers](RegionalLayers.md) kept conflicts frozen after a second exclusion. Here the bases and a common exponential family of indices are fixed **before** the second deletion. We recompute the conflicts afterwards. Discarding a small part of the label list separately in each layer lets one list serve enough layers to absorb loss of triangle supports.

## 1. The tradeoff

Use a four-clique-free graph $G$ of maximum order $n=L(C)$ at safe cap $C$. Safety excludes triangles and edges without triangle support. Write $H=G-Y$, prescribe a safe seed $X$ in $H$, charge $D\subseteq V(H)-X$ for reuse, put $F=V(H)-(D\cup X)$ and $t(S)=C-|S\cap F|$. Fix any region $W$ of size at least $\eta n$ with $\eta>0$ fixed. Write
$$
 K_0=|Y|+|D|+(C+1)|X|,\qquad K=K_0+4hC .
$$
Let $B_j$ be the minimum number of vertices whose deletion from $G$ leaves intrinsic rank at most $C-j$. For fixed $0<\delta<1/3$ assume
$$
 K<B_j,\qquad C^\delta\le j\le C^{1-\delta},\qquad
 h\ge1,\qquad h\log C=o(j),\qquad K=o(n).                       \tag{1}
$$
All assertions are for large $C$.

One can fix $2h$ disjoint bases $B^{(i)}\subseteq F$ of size at least $C-j$ safe with $X$, an independent list $I\subseteq W\cap F$ outside the bases, and a family $\mathcal A$ of $\exp(\Omega(j))$ indices $A\subseteq I$ of size $s=\Theta(j/\log C)$. Constants may depend on $\eta,\delta$. For **every** $Z\subseteq V(H)-X$ for which $X$ stays safe in $H-Z$ and
$$
              \sum_i |B^{(i)}\cap N_H[Z]|\le hj,\qquad |I\cap Z|\le j,  \tag{2}
$$
the following hold. In particular $|Z|\le hj/(C+1)$ suffices for (2).

* At least $h$ layers survive. Each has a list $I_i(Z)\subseteq I$ missing only a polynomially small fraction of the coordinates.
* All but an $\exp(-\Omega(j))$ fraction of the **same indices** work simultaneously in every surviving layer. Each gives an inclusion-maximal intrinsically safe set of $H-Z$ through $X$ of depth at most $3j$, with exact trace $A\cap I_i(Z)$ there. Traces for distinct working indices differ in at least $s/2$ positions in every surviving layer. Each selection retains all but at most $2j$ points of its own base.
* One may keep $\exp(\Omega(j))$ common indices at one fixed depth per surviving layer. This last filtering may depend on $Z$. Each layer then shatters $\Omega(j/\log C)$ of its coordinates by the subset count in [ConditionalDepth](ConditionalDepth.md#3-inverting-the-test).

For $Z=\varnothing$ we can arrange fixed depths for the entire original family. The maximal extensions can change after deletion. The indices agree before restriction, and the surviving coordinate sets can differ between layers.

## 2. Many layers with a common list

Every vertex has degree at most $C$ since its neighbourhood is safe. Construct $4h$ disjoint bases successively as in RegionalLayers. Exclude $Y,D,X,N_H(X)$ and earlier bases. Fewer than $B_j$ points have been excluded, so the remainder contains an intrinsically safe set of size at least $C-j$. This set remains safe in $H$ and may take $X$. Choose a largest base in the available region safe with $X$ in $H$. Every label still available after the last step has a blocker on each base, a bare neighbour or a pair making a triangle with the label. No seed point is needed.

The available part of $W$ has order $\Omega(n)$. Take a uniform sample of $N=\lfloor C^{1-\delta/2}\rfloor$ points there. The [Ramsey lower bound](https://arxiv.org/abs/1302.6279) gives $n\ge M(C)=\Omega(C^2/\log C)$. Expected internal edge count is $O(N^2 C/n)=o(N)$. For each base expected sample incidence count is $O(N C^2/n)=O(N\log C)$. Call two labels crowded in a layer if they share a base neighbour. The expected count of crowded pairs per layer is at most
$$
                  O(N^2 C^3/n^2)=O(N C^{-\delta/2}\log^2 C),
$$
since each base point has at most $C$ neighbours. By Markov's inequality take at most $N/2$ internal edges and at most four times the expected totals of incidences and crowded pairs simultaneously. Remove one endpoint per internal edge to obtain $I$, of size at least $N/2$. Discard layers exceeding four times either resulting average, losing at most half the layers in all. Retain $2h$ layers. In each the mean base degree of labels is at most $L=c_\eta\log C$ and at most $O(N C^{-\delta/2}\log^2 C)$ labels participate in crowded pairs.

In each layer separately mark as unavailable all crowded labels and all labels with more than $C^{\delta/4}$ base neighbours. At most $|I|C^{-\delta/6}$ coordinates are lost per layer for large $C$. On the rest all neighbourhoods on the base are disjoint. At each retained label $u$ fix a smallest transversal $P_{iu}$ of its blockers on that base, and set $m_{iu}=|P_{iu}|$. Set $m_{iu}=0$ for unavailable labels. Each layer has mean cost at most $L$.

## 3. Paying for lost tips

Given $Z$ satisfying (2), retain all layers losing at most $j$ base points to $N_H[Z]$. At least $h$ remain. Write $B'_i=B^{(i)}-N_H[Z]$. From that layer's available labels remove those in $Z$ and those with any base neighbour lost. Disjoint neighbourhoods cost at most $j$ labels for the second removal. This defines $I_i(Z)$. At most $|I|C^{-\delta/8}$ points of $I$ are missing for large $C$. Disjointness of the bases gives (2) whenever $|Z|(C+1)\le hj$, using $h\le C+1$.

Given an index with $\sum_{u\in A}m_{iu}\le j$, put $A_i=A\cap I_i(Z)$. Start with
$$
              X\cup A_i\cup
              \left(B'_i-\bigcup_{u\in A_i}P_{iu}\right).              \tag{3}
$$
This was safe in $H$ by independence and the transversal test. **Every edge touching the retained base keeps all its old tips**, since its base endpoint has no neighbour in $Z$. Labels have no contacts to one another or to $X$, and internal seed safety was assumed. Hence (3) is intrinsically safe in $H-Z$. Each unselected label of $I_i(Z)$ keeps a whole blocker. Every removed transversal point still has a blocker showing it cannot return, by minimality and disjointness. All these original conflicts persist since their vertices survive. Thus the trace is exact even after a maximal extension in $H-Z$. Counting base losses proves the depth estimate.

## 4. One family before any deletions

Take $s=\lfloor j/(4L)\rfloor$ and a uniform $s$-subset of $I$. With probability $1-o(1)$ it has cost at most $j$ in all $2h$ layers. Indeed set $R=C^{\delta/4}$. The exponential moment of the sample cost divided by $R$ in each layer is at most $\exp((e-1)sL/R)$ by the elementary symmetric mean inequality and the chord bound on $[0,1]$, as in [RegionalLayers, Section 3](RegionalLayers.md#3-paying-all-layers-at-once). The tail is at most $\exp(-\Omega(j/R))$, sufficient for a union bound.

Also require that at most $s/8$ coordinates are unavailable in each original layer. For **any** fixed $E\subseteq I$ of size at most $|I|C^{-\delta/8}$ the probability of hitting $E$ more than $s/8$ times is at most
$$
                         2^s C^{-\delta s/64}=\exp(-\Omega(j))
$$
by counting sample positions. Thus a $1-o(1)$ fraction of all indices meet both requirements. Choose maximal extensions of (3) for $Z=\varnothing$ and pigeonhole their $2h$ depths. This leaves a class of density at least $(1-o(1))/(3j+1)^{2h}=\exp(-o(j))$ among all indices.

Draw $m=\lfloor\exp(cj)\rfloor$ independent indices from this class. For a sufficiently small constant $c>0$, the probability of hitting any fixed such $E$ more than $s/8$ times in a single draw is at most $\exp(-4cj)$, even after conditioning on the class. With probability tending to one every pair of draws intersects in at most $s/8$ points by the same estimate with $E$ the first draw ($s/|I|\le C^{-\delta/8}$). Moreover with probability tending to one **every** such $E$ spoils at most $\lceil\sqrt m\rceil$ indices. The union bound for failure is at most
$$
           2^{|I|}\binom m{\lceil\sqrt m\rceil}
                    \exp(-4cj\lceil\sqrt m\rceil)=o(1).
$$
Fix a successful family. For any admissible $Z$, discard at most $2h\lceil\sqrt m\rceil$ indices using the estimate for each missing coordinate set. All remaining traces have size at least $7s/8$ and pairwise intersections at most $s/8$, more than sufficient for separation. Repeating depth filtering costs only $\exp(o(j))$.

## 5. Prices and limits

Always $B_j\ge M(j)+1$ by disjoint union, where $M(j)$ is the triangle-free Ramsey order at independence cap $j$. For $K_0\le C(\log C)^{O(1)}$ and a deletion budget $z=\lceil C^\beta\rceil$, $0\le\beta<1$, take
$$
 h=\lceil C^{(1+2\beta)/3}\rceil,\qquad
 j=\lceil L_1\sqrt{hC\log C}\rceil
$$
with a sufficiently large absolute constant $L_1$. Then $hj\ge z(C+1)$ eventually and (1) holds for sufficiently small fixed $\delta$. This gives depth $C^{(2+\beta)/3+o(1)}$ even for adversarial deletions. For an empty seed there is no qualification on the deleted vertices.

A stronger actual Ramsey difference can restore square-root depth. At a least failure $B_j\ge n-M(C-j)$. If this difference is at least $c n j/C$ for a positive constant $c$ at $j=\lceil L_2\sqrt{C\log C}\rceil$, take $h=\lceil(C+1)/j\rceil$. Under the same initial bill (1) holds for sufficiently large $L_2$ depending on $c$, and every single deletion preserving the seed is covered. This is conditional on the difference at that scale.

The theorem gives a family resistant to loss of actual supports. It does not show that the number of regional entrants exceeds the depth, which is required by ordinary copy recovery. [Checks](intrinsic_layers.py) test the deletion step and an example where forgetting lost tips fails.
