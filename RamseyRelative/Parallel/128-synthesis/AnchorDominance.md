# When the direct Ramsey prices dominate paired completion

The adjacent-anchor construction has two independent costs. Even if the protected groups are very large, the **auxiliary graph itself** limits how cheaply its matched endpoints can be removed. Combining these costs excludes all paired completions at a family of record caps. This includes arbitrary auxiliary triangle-free graphs and induced matchings beyond the greedy supply guarantee.

## 1. Two scalar screens

Use the notation and full subset guarantee of [PairedAnchors](PairedAnchors.md). The protected part has price $p=P(A)$. There are $t\ge1$ disjoint bipartite groups, anticomplete to one another in the union of the template and the label graph. Their union $T$ has size $w$. Write $\lambda$ for the joint credit, $0\le\lambda\le t$. Let $F$ be **any** triangle-free graph of independence number at most $b$ containing an induced matching of $t$ edges. Put
$$
 d=|F|-2t,\qquad s=b-\lambda,\qquad c=p+s,\qquad r=c-b=p-\lambda .
$$
The completion adds $d$ sites at final cap $c$. In particular $t\le b$ by choosing one end per edge. Write $M(q)$ for the maximum triangle-free order at independence number at most $q$.

Say the completion improves on a direct price if its left side in [the order comparison](PairedAnchors.md#3-price-and-its-limitations) strictly exceeds that direct left side. This is necessary to give a new contradiction when the direct tests have already passed. At a least failing cap $C$ use $B_x=n-M(x)$ for $x<C$, $B_C=0$, $n=L(C)>M(C)$, and $c\le C$.

To improve on both keeping $A$ and dropping $T$, one needs
$$
 \begin{aligned}
          M(c)-M(p)&<d,\\
          M(c)-M(r)-M(b)&< w+d-M(b)\le w-2t\le r-t.             \tag{1}
 \end{aligned}
$$
Indeed $P(A-T)\le r$ by the credit formula. The two direct left sides are $|A|+B_p$ and $|A|-w+B_{P(A-T)}$, against $|A|+d+B_c$. For $x\le c$ one has $B_x-B_c\ge M(c)-M(x)$, including the boundary $c=C$. Finally $w\le p$ since the larger shores together give at least $w/2$ independent labels that can all repeat in the price calculation.

**Finite exclusion.** If $b\ge r$, $r>0$ and $b\ge3$, the [ordinary merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) gives $M(c)-M(r)-M(b)\ge r+1$, contradicting (1). If $r=0$, the second line already fails. Thus for $c\ge6$ any improvement needs
$$
                  c-2b\ge 2t-\lambda+2,\qquad w>b+2t+1          \tag{2}
$$
by applying the merge again with smaller input $b\ge1$ and using $w\le p=c-b+\lambda$. In particular a balanced or larger auxiliary cap cannot help, regardless of the group widths.

## 2. The cost inside the auxiliary graph

On the $d$ remaining vertices start with their induced graph. For each reserved edge $uv$ add every pair between the remaining neighbours of $u$ and those of $v$. These two neighbourhoods are disjoint. An independent set in this enlarged graph can take one further endpoint of **each** reserved edge simultaneously. Indeed it misses a shore at each pair, and the chosen endpoints are independent by the induced matching. Its size is therefore at most $b-t$.

All degrees in $F$ are at most $b$. Thus the enlarged graph has at most $bd/2+tb^2$ edges. Counting the expected number of vertices first in their closed neighbourhoods in a uniform ordering and applying Cauchy gives
$$
          \boxed{\qquad d^2\le (b-t)((b+1)d+2tb^2).\qquad}        \tag{3}
$$
The first vertices form an independent set and their expected number is the sum of the reciprocal closed degrees. For $d=0$ the inequality is immediate. Thus positive gain requires $s\ge b-t\ge1$, and
$$
          \frac d s\le b+1+\frac{2tb^2}{d},
          \qquad \frac d s\le b+1+b\sqrt{2t/s}\le 4b^{3/2}.       \tag{4}
$$
The second bound follows by solving the quadratic with $s$ replacing $b-t$. This prevents an arbitrarily large induced matching from concealing a large retained graph at tiny additional cap.

## 3. A uniform exclusion at record caps

Use natural logarithms and define, for $x\ge1$,
$$
                f(x)=M(x)/x-64(\log x)^3 .
$$

**Theorem.** At every sufficiently large $c$ with $f(c)\ge f(x)$ for all $1\le x<c$, **no** paired completion above improves on both direct prices. Among $1,\ldots,N$ there are $\Omega(N/\log N)$ such caps. It suffices for each individual test to check the score at just $p,r,b$ against $c$.

**Proof.** We use only the eventual lower bound $M(x)\ge x^2/(3\log x)$, for example from [Hefty, Horn, King and Pfender](https://arxiv.org/abs/2510.19718). Assume (1), so $d>0$, $p<c$, and by (2) $r>b$. The comparison with $p$ gives
$$
          d>M(c)-M(p)\ge s M(c)/c\ge sc/(3\log c).
$$
By (4), $b>c^{3/5}$ for large $c$, since $4c^{9/10}<c/(3\log c)$ eventually. Now $M(b)>4c$ for large $c$. Disjoint union gives $M(c)\ge M(r)+M(b)$, so (1) gives
$$
             d>M(b)-w\ge M(b)-c\ge b^2/(4\log b).
$$
Using the first bound of (4) with $t\le b$ yields $d/s\le10b\log b$, whence
$$
                       b>c/(30(\log c)^2).
$$
Finally the comparisons with $b,r$ imply
$$
 \begin{aligned}
  M(c)-M(r)-M(b)
     &\ge64\left[r(\log^3 c-\log^3 r)+b(\log^3 c-\log^3 b)\right]\\
     &\ge64b(\log c)^2\log(c/b)>c .
 \end{aligned}
$$
Here $b<c/2$ and $64\log 2>30$. This contradicts (1).

For the count, deleting a closed neighbourhood from a triangle-free extremizer gives $M(x)-M(x-1)\le x+1$. Hence $f(x)-f(x-1)\le2$ for $x\ge2$. Each increase of the running maximum costs a new record and is at most two. Since $f(N)=\Omega(N/\log N)$, this proves the count. No monotonicity of the individual Ramsey jumps is assumed.

## 4. What remains

For large $c$ a surviving proposal must exhibit a **strictly larger score at a smaller cap**. More precisely either $f(p)>f(c)$, or $b>c/(30\log^2 c)$ and at least one of $f(b),f(c-b)$ exceeds $f(c)$. The latter case also needs the small merge surplus in (1). This is a restriction on actual Ramsey orders. A descent in score does not turn an installation at one cap into a counterexample at another. There is no reason yet that the least failure must occur at a record cap.

The conclusion is confined to the order bound $p+b-\lambda$ and the specified paired construction. It does not rule out a lower actual rank than this certificate, or other interfaces. [Checks](anchor_dominance.py) test the auxiliary comparison and the two scalar screens. The proof is symbolic.
