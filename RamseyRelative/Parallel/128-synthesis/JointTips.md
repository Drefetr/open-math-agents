# Repeated tips on one exterior selection

The extra edges of [ReverseStars](ReverseStars.md#repeated-tips-force-other-edges) can be made simultaneous across many centres. The idea is to spend the same deletion budget twice in the proof. During selection, exclude the closed neighbourhoods of previously chosen tips and use the remaining budget to force another group. At the end, exclude just those neighbourhoods and extend all the tips together. The trial deletions do not accumulate.

There are two bounds. The first gives polynomially many groups with polynomially many tips per group and one additional pair per tip. The second gives a growing number of additional pairs per tip. The second uses the independence estimate cited in [PatternSampling](PatternSampling.md#1-point-sampling-with-the-exact-overlap-correction).

## 1. Common setting and the budget

Use the [cleared exterior](ExteriorContacts.md) $O$ of an exact original safe maximum $S$ of size $C$ at the least failing cap. The graph is four-clique-free. We work with original bare edges and triangles throughout, except when explicitly taking an intrinsic maximum after deletion. In particular every vertex has degree at most $C$, and no adjacent points of $O$ share a neighbour in $S$. Write
$$
 J_x=G[N(x)\cap S],\qquad k=n-|O|,\qquad K=|O|-M(C-D)>0 .
$$
Take $D,t,R$ as in [ReverseStars, Section 1](ReverseStars.md#1-a-finite-alternative). Suppose no originally safe $T\subseteq O$ of size at least $C-D$ has $D$ owners each supplying $t$ edges of $J_x$, a matching across all owners. Otherwise the reverse matching outcome there already applies.

We use its following consequence. For every $A\subseteq S$ of size at least $C/2$ and $Y\subseteq O$ of size below $K$, some $x\in O-Y$ tips a star of $R$ leaves in $J_x[A]$. Indeed an intrinsic maximum after the deletion has size greater than $C-D$ by smaller-cap comparison. It is originally safe, so the star theorem applies.

Let $l,w,r$ be positive integers, $m=lw$. We will take $l$ groups of $w$ tips, each group with its own centre. Allow a common exterior veto $Y_0$ and a trial veto of size at most $B$ which can be chosen anew before each group. Require
$$
      |Y_0|+m(C+1)+B+C(w-1)<K.                                  \tag{1}
$$
For each group exclude $Y_0$, the current trial veto and the closed neighbourhoods of all previously selected tips. Whenever the available base $A$ still has size at least $C/2$, some centre in $A$ has at least $w$ distinct remaining tips, each supplying an $R$-star at that centre inside $A$. Otherwise deleting the union of the candidate lists costs at most $C(w-1)$ more and contradicts the preceding consequence.

Every group is independent since its tips share a neighbour on $S$. Different groups are anticomplete by construction. Write $X$ for the resulting independent set of $m$ tips. At the end take an intrinsic maximum $U$ on
$$
                  O-(Y_0\cup N[X]).
$$
The bill is below $K$. Thus $|U|>C-D$ and $T=U\cup X$ is originally safe, with $|T|>C-D+m$. In particular if $m\ge D$ this is already a contradiction. The trial vetoes need not be avoided by $U$.

## 2. Polynomial multiplicity without a sampling input

Take $B=0$, $w\ge 8$, $r\ge 8$, $2wr\le R$ and $l+2mr\le C/2$. In each group choose $2r$ leaves per tip greedily, all distinct. Exclude the entire reservation of centres and leaves at later steps. This is possible by the hypotheses even if the $w$ stars have identical leaf sets.

After all groups are chosen, let $Z$ be their $l$ centres. Greedily choose a maximal matching of edges in $S-Z$, each witnessed by a different tip of $X$. If there are $a$ matched tips, the $2a$ endpoints hit every remaining edge for the unused tips outside $Z$. Deleting those endpoints and $Z$ from $S$ therefore admits all unused tips simultaneously. Indeed they are independent and all mixed conflicts are of the form $xij$ with $i,j\in S$. The cap gives
$$
                      m-a\le l+2a,\qquad a\ge(m-l)/3 .
$$
Remove the matching endpoints from every leaf list. Fewer than or equal to $2a/r$ tips lose more than $r$ leaves, by global disjointness. At least $(1-2/r)a\ge 7m/32$ matched tips retain $r$ leaves. At least $l/16$ groups thus have at least $w/8$ such tips, since otherwise their total is at most $l w/16+lw/8$. Keep those groups and tips and trim the lists to $r$ leaves.

Each retained tip now has a full star plus an additional edge avoiding all centres and all retained leaves. These extra edges form one matching. All tips still occur in the same $T$. This proves the assertion even though any one group's original list of tips could have supplied very few of the extra edges in the maximal matching.

For example let $k=O(C^{1+g})$, $g<\sigma<1$, $D=\lceil C^{(1+\sigma)/2}\rceil$ and $t=R=\lfloor(C/D)^{1/2}\rfloor$. As in ReverseStars, $K=\Omega(C^{1+\sigma}/\log C)$. With $Y_0$ empty one may take $w=r=\lfloor C^\theta\rfloor$ for any $0<\theta<\min(\sigma,(1-\sigma)/8)$ and $l=\lfloor c C^\sigma/(w\log C)\rfloor$ for a sufficiently small constant $c>0$. This retains $\Omega(C^\sigma/\log C)$ tips.

## 3. A growing matching at each repeated tip

Let $p$ be the desired number of additional pairs per tip. Put
$$
            q=l+m(2p+r),\qquad h=1+w(2p+r).
$$
Assume $q\le C/2$, $R\ge w(2p+r)$ and for **each** $Q\subseteq S$ with $|Q|\le q$,
$$
             |\{x\in O:\nu(J_x-Q)<h\}|\le B.                    \tag{2}
$$
Use exactly this bad set for the trial veto before each group, with $Q$ the previously reserved base points. Take $A=S-Q$. After choosing the group, reserve its centre. Process the $w$ tips in order. From each tip's matching of size $h$ discard edges meeting the centre and any new reservations in this group. At most $1+(w-1)(2p+r)$ edges are lost, leaving at least $p$. Take those $p$ edges, then take $r$ leaves avoiding all reserved points. The bound on $R$ permits this even on the last tip. This realizes every group without thinning, with one global matching of $mp$ edges avoiding every chosen star vertex.

### A simultaneous price

For any subset $P$ of the retained tips, let $c(P)$ count the groups it meets. In either construction, with $p=1$ in Section 2,
$$
       (S-Z')\cup P\text{ originally safe}
          \quad\Longrightarrow\quad
       \boxed{|Z'|\ge p|P|+c(P).}                               \tag{3}
$$
The disjoint additional pairs cost one point each, and at least one point of each occupied star group is needed. More precisely, each occupied group whose centre survives costs $r$ points for every selected tip in that group in addition to the matching bill. This uses the same assignments for every $P$.

### Obtaining the trial veto bound

Here is one regime giving (2) at every step. Let $L=\log C$, $k=O(C^{1+g})$ for fixed $g<1$, and take
$$
  D=\lceil C/L^2\rceil,\quad t=\lfloor L^{1/2}\rfloor,\quad
  R=\lfloor L\rfloor.
$$
The hypotheses of ReverseStars hold since the edge lower bound there is $\Omega(CL^2\log L)$, whereas $2tRC=O(CL^{3/2})$. There is a constant $\kappa>0$ with $K\ge \kappa C^2/L^5$ for sufficiently large $C$ by disjoint union and Ramsey growth. Set
$$
 B=\lfloor\kappa C^2/(4L^5)\rfloor,\quad
 w=\lfloor L^{1/4}\rfloor,\quad p=r=\lfloor c L^{3/4}/\log L\rfloor,\quad
 l=\left\lfloor\frac{\kappa C}{8w L^5}\right\rfloor .
$$
Take $Y_0$ empty. Then (1) holds and $q=O(C/(L^4\log L))$, $h\le 1+3cL/\log L$. Choose $c$ sufficiently small.

Suppose more than $B$ points fail (2) for one $Q$. Use the [disjoint-neighbourhood bin inequality](ExteriorContacts.md#2-many-simultaneous-requests-in-the-reverse-direction) with $N>B$ bad points, cover sizes padded to $2h$, $s=\lceil A L^4\rceil$ colours and $\rho=s^{1-2h}$. It gives
$$
           \rho N\phi(\rho C/s)\le C+(s-1)|Q| ,
           \qquad \phi(u)=c_0\log(u+2)/(u+1).
$$
The inequality is finite. For clarity, the padded covers are endpoints of maximal matchings outside $Q$ with private dummies. Adjacent points have disjoint covers. A bin collects points whose entire cover has that colour. The probability of retaining a point is $\rho$, and the probability of putting adjacent points together is $\rho^2/s$. An independent subset of one bin enters after deleting $Q$ and its colour. Summing and applying the weighted independence estimate gives the display. This is the sole use of the [preprint input in PatternSampling](PatternSampling.md#1-point-sampling-with-the-exact-overlap-correction).

For every fixed $A$, small enough $c$ gives $s^{-2h}\ge C^{-1/2}$. The left side is at least $c_1 s N L/C$ for an absolute $c_1>0$. Choose $A$ large enough in terms of $\kappa,c_1$ to exceed $2C$. The right side is $C+o(C)$, a contradiction. This proof is deterministic for arbitrary $Q$, so the trial sets may change adaptively.

Consequently, in the absence of the reverse matching outcome, one $T$ contains $\Theta(C/L^5)$ independent tips with $p/t\to\infty$, even with the repeated centres and the simultaneous star reservations. Constant $w\ge2$ is also possible with $p=r=\lfloor c L/(w\log L)\rfloor$ and the corresponding formula for $l$.

## 4. What remains

The one-tip orientation control of ReverseStars cannot realize even Section 2. The repeated-tip obstruction now requires a simultaneous matching outside the stars in the very same comparison. There is still a quantitative gap. At the displayed logarithmic scale the planted population is $o(D)$ and even $mp=o(D)$. A near-maximum could spend its entire required omission bill within its available deficit. The extension does not show that the selected tips lie in an exact maximum, or that the Ramsey comparison follows. [Checks](joint_tips.py) test the packing, simultaneous prices, trial veto changes and common extension on finite cuts. These are paper proofs.
