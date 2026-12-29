# What cuts of a first failure must look like

**Paper synthesis.** The new input to the cut arguments is the intrinsic witness excess already available in the general development. It gives an independent four-set of marked neighbours somewhere in *every* unsignable domain. This removes the missing-contact condition from the useful separator bound, strengthens the many-component test and constrains a tight bare separator. [Cut77.lean](Cut77.lean) checks the Ramsey arithmetic in §§2 and 4 under the displayed inputs. The reductions to those inputs are mathematical arguments here.

Write $M(r)=M_3(r)$, $M(0)=0$ and $\Delta(r)=M(r)-M(r-1)$. In a finite $K_4$-free graph a bare edge has no triangle and every other edge is marked. A safe set contains no bare edge or triangle. Write $\rho(D)$ for maximum safe size on $D$ with **ambient** markings and call a set attaining it a top. Intrinsic safety in an induced restriction implies ambient safety. We use the triangle-free order comparison at smaller caps only. No trace transfers to a graph chosen by order.

Assume a least failing cap $C$ and restrict to $n=M(C)+1$. Thus $|D|\le M(r)$ when $\rho(D)\le r<C$. The rank is $C$. A signing splitting every triangle would give the comparison by keeping one sign and all bare edges. Additional edge optimizations are local to the statements using them.

## 1. A witness inside a domain

Suppose $G[D]$ admits no good signing. Choose a minimal unsignable edge subgraph $Q$ there. Every edge lies in at least two triangles of $Q$, since otherwise a signing off that edge extends. Add isolates up to the ambient type. This gives exactly a `Witness G Q` in [Baseline](https://github.com/Drefetr/open-math-agents/blob/ec36dac83749dea747cebcba658966d24645b8a3/Cap18Research/Lean134/sources/Baseline.lean). The [intrinsic theorem](https://github.com/Drefetr/open-math-agents/blob/ec36dac83749dea747cebcba658966d24645b8a3/Cap18Research/Lean134/sources/WitnessProject.lean) `Erdos151.Cap18.project_intrinsic16` gives

$$
 \sum_{x\in\mathrm{supp}(Q)}(d_Q(x)-8)\ge16 .
$$

Here only the $K_4$ exclusion and the witness are arguments. There is no numerical order or cap premise. This synthesis uses the statement as an existing input. The two local builds do not recompile its source chain.

Some $x$ therefore has at least nine $Q$-neighbours. They lie in $D$, are ambient marked neighbours of $x$ and induce a triangle-free graph even with all host edges. Nine such points contain four independent ones. Indeed in the absence of four, every degree on nine points is at most three by neighbourhood independence and at least three by the independent triple on any six non-neighbours. This violates parity. Also $N_G(x)\cap D$ is safe, since every edge there has witness $x$ and a triangle would give a $K_4$. Thus $\rho(D)\ge9$.

If $\rho(D)\le r\le C$, keep four such independent neighbours and erase $x$ and its other neighbours in $D$. Every remaining ambient-safe set can take $x$. Consequently

$$
 |D|\le M(r-1)+r-3. \tag{1}
$$

In particular $\Delta(C)\le C-4$ at a failure, and $\Delta(r)\le r-3$ for an unsignable domain of order $M(r)$ and rank $r\le C$. These are necessary conditions on the indicated hosts.

**Small ranks.** [61, Rank](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md) proves comparison through ten independently. There is a useful improvement at nine. In its §1 every supported $Q$-degree is at least eight, by extending a signing across a link on at most seven vertices. At rank nine every degree is eight or nine. At least sixteen of the $q$ supported points have degree nine by the excess bound. For $N=|D|$, the averaged bound for $2N$ in that section is at most 70 per degree-eight point and 65 per degree-nine point. Hence $q\le N\le35$ and $2N\le70-80/q<68$. Thus $N\le33$. At ten use 61's repeated-contact bound $N\le42$. The 35-vertex cap-eight graph of 59, the four-point step and 61's cyclic cap-ten example give $M(9)\ge39$ and $M(10)\ge45$.

For any unsignable domain of rank $r<C$ use the lower bound on its deficit

$$
 M(r)-|D|\ \ge\ d(r),\qquad
 d(9)=6,\quad d(10)=3,\quad d(r)=0\quad(r\ge11). \tag{2}
$$

The same lower bound holds at a specified budget $9\le r<C$ above its actual rank by the same arguments. In particular the full-order unsignable block of [65 §1](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) forces $a\ge11$, hence $C=2a-1\ge21$ in the six-constraint residual.

## 2. The separator inequality for every vertex on the smaller shore

Partition into $A,Z,B$ with $A,B$ anticomplete. Write $u=|A|$, $v=|B|$, $t=|Z|$, $a=\rho(A)$, $b=C-a$. Assume $2\le a\le b$ and $b\ge3$. Then $\rho(B)\le b$. For $x\in A$ let $f$ be the largest independent set among its ambient marked neighbours in $A$, $\sigma=a-d_A(x)$ and $z=d_Z(x)$. We claim

$$
 \boxed{t\ge\Delta(C)+2+f.} \tag{3}
$$

In particular **an unsignable smaller shore requires $t\ge\Delta(C)+6$**, even if $x$ sees every point of the separator. Taking $Z$ to be all outside neighbours applies this to a whole nontrivial marked component of rank at most $C/2$ in a minimum-marked failure. [63, Cuts §1](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Cuts.md) used a missed point of $Z$ for (3) and obtained $\Delta(C)+5$ for such components.

Keep a maximizing independent set $I$ and put $H=(A\setminus N[x])\cup I$. Returning $x$ bounds $|H|\le M(a-1)$. The same return on the whole host gives $\Delta(C)+f\le d_G(x)$. Define $e_H=M(a-1)-|H|$ and $e_B=M(b)-v$. Applying the two-block merge at $(a-1,b)$ yields

$$
 t\ge \Delta(C)+f+\sigma+e_H+e_B .
$$

This suffices for $\sigma\ge2$. At $\sigma=0,1$ every ambient-safe set of $B\cup (N(x)\cap Z)$ can take $N(x)\cap A$, since both neighbourhood parts together are safe and $A,B$ are anticomplete. Thus $v+z\le M(b+\sigma)$.

* At zero, $e_B\ge z$, so the merge at $(a,b)$ gives $t\ge a+2+z\ge\Delta(C)+f+2$.
* At one, the merge at $(a-1,b+1)$ gives $u+v+t\ge M(a-1)+M(b+1)+a+1$. Now $u+f\le M(a-1)+a$, so **$t-z\ge f+1$**. Choose any missed point $w$. If $e_H=e_B=0$, then $H+w,B+w$ have safe sets of sizes $a,b+1$ respectively by smaller-cap comparison. Each uses $w$. Their union can take $x$ since $xw$ is absent, $I$ is independent and all its spokes are marked. This gives $C+1$, impossible.

This proves (3). The conditional arithmetic statement is `cut_return`. In particular its `miss` premise is the simultaneous deficit just proved, required only after a missed point exists.

## 3. Joint outside contacts of many marked components

Minimize marked count at the fixed cap and order, with **either** secondary optimization or none. Each whole marked component with an edge is unsignable. Otherwise sign its marks and delete the negative ones. Every triangle it meets is internal, lost triangles have positive edges that become bare and no old bare edge disappears. This preserves the cap and reduces marks.

Take $k\ge2$ pairwise anticomplete such components $A_i$, in decreasing rank $a_i$, indexed from zero. Choose **any** top in each. Write $X$ for the union of their neighbours outside the components, $R=\sum_i a_i\le C$ and $w_i$ for the number of ones in the binary expansion of $i$. The outside remainder can take all the chosen tops. Thus, as in [63, Tops §4](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Tops.md),

$$
 |X|\ge1+M(C)-M(C-R)-\sum_i |A_i|.
$$

The rank-weighted merge tree of [63 §3](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/README.md) earns $k-1+\sum_i w_i a_i$ by splitting each descending list at the largest power of two strictly below its length. The right child earns its total rank at that merge, plus one. Each right turn deletes a leading one bit.

For $R<C$, merge the remainder at rank $C-R$ to earn a further $\min(R,C-R)+1$. For $R=C$, $X$ is nonempty by the order bound. A point $x\in X$ must be blocked on some $A_i$, meaning $\rho(A_i+x)=a_i$. Otherwise combine the witnessing increases through $x$. Crucially $A_i+x$ still contains the same unsignable subgraph. Applying (2) there gives $M(a_i)-|A_i|\ge 1+d(a_i)$, even when $d(a_i)>0$. We obtain

$$
 |X|\ge k+\sum_{i<k}(w_i a_i+d(a_i))+
 \begin{cases}1 &R=C,\\ \min(R,C-R)+1 &R<C.\end{cases} \tag{4}
$$

In particular $|X|\ge k+1+\sum_{i<k}(11w_i-2(w_i-3)_+)$. This minimizes the summands over the three regimes in (2) separately. The result bounds **distinct labels**, even when several tops share neighbours.

| Number of components | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| 63's bound | 11 | 37 | 105 | 273 |
| (4), independent of ranks | 14 | 49 | 141 | 367 |

For an ordinary separator with two anticomplete unsignable shores the same deficit argument applies even if the incident edges to the separator are marked. In detail, let $m$ be the lesser shore rank and $j$ the unused rank. The two-block and iterated thirteen-point bounds give $t\ge m+2+4j+\lfloor j/3\rfloor$ plus the two deficits. At $j=0$ the enlarged-shore argument adds one to their joint lower bound. Hence $t\ge18$ at $m=9$, $t\ge16$ at $m=10$ and $t\ge m+3$ thereafter.

## 4. Fourteen bare separator vertices

Assume equality $t=14$ in the two-shore setting just described and every incidence at $Z$ bare. Now $m=11$, $a+b=C$ for the **actual** ranks, and
$M(C)=M(a)+M(b)+m+1$. Rename the shores so $|A|=M(a)-1$ and $|B|=M(b)$ irrespective of their rank order. Each $A+x$ has rank $a$ since $B+x$ has rank at least $b+1$. Therefore each $A$-row $N_A(x)$ meets every top of $A$. Moreover $Z$ is independent. An edge $xy$ would be bare, keeping $A+x+y$ at rank $a$ above its order bound.

On $Z$ join $x,y$ in a graph $L$ if $N_A(x)\cup N_A(y)$ contains a host edge. **Every induced bipartite subgraph of $L$ has at most nine vertices.** Thus even deleting four labels leaves an odd cycle in the row-conflict graph.

For nonempty $Y\subseteq Z$ write $f_A(Y)=a-\rho(A\setminus N_A(Y))$. A singleton has value one. Indeed if the drop were at least two, install two nonadjacent copies of $x$ over $A$ with that same independent row. All new edges are bare. One copy hits every old top and both together cost two ranks, giving order $M(a)+1$ at cap $a$, impossible.

More generally if $L[Y]$ is bipartite and $|Y|\ge2$, split it into two nonempty independent classes. Each class gives one independent row by taking the union of its $A$-rows. Each hits every top. The very same two-site argument shows $f_A(Y)=1$. Every nonempty subset inherits this conclusion. A safe set in $B\cup Y$ meeting $Y$ can therefore take $a-1$ points of $A$ avoiding the relevant rows. Thus $\rho(B\cup Y)\le b+1$. As $B$ is unsignable, (1) gives $|Y|\le b-2$. Smaller-cap comparison also gives $|Y|\le\Delta(b+1)$.

For any $x\in Z$, $A+x$ is unsignable of order $M(a)$, hence $\Delta(a)\le a-3$ by (1). Apply the merge at $(a-1,b+1)$, sorting the inputs first. Equality at $(a,b)$ gives
$$
 \Delta(b+1)\le \Delta(a)+m-\min(a-1,b+1)\le a-2 .
$$
This last comparison is `tight_rows`. Hence $|Y|\le m-2=9$. This conclusion requires neither the minimum-bare criticality of 61 nor the maximum-bare diameter condition of 66.

The arguments do not produce a separator in every first failure. A spanning marked component, for example, supplies no second component for (4).
