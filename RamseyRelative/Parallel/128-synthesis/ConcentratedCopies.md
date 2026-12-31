# Concentrated copies and triangles with surviving support

[PoolBoundary](PoolBoundary.md) gave a family resistant to mixing one pool but vulnerable to concentrating copies in a few modules. The modules are unnecessary for the recovery. We give a size-only test for triangle-free hosts and a version for arbitrary links. In the latter case one can force **one fixed sample** with a robust system of doubly supported edges. It is important to remove the previously selected vertices in the copy experiment.

The counting step adapts the common-extension argument in the proof of Theorem 2.2 of [Alon and Sudakov, On graphs with subgraphs of large independence numbers](https://web.math.princeton.edu/~nalon/PDFS/erdoshajnal2.pdf). Here each round has a separate physical deletion bill and a sample must produce an actual excess. Individually eligible points may still form forbidden triples across rounds.

## 1. What a losing sample must contain

Use a four-clique-free host $R$ after $k$ deletions from a graph of order $n$, aiming at cap $C$. Fix a pool $I$ of size $N$ in $R$. Freeze the conflicts of $R$ (triangles and bare edges). Assume:

* Every safe set meets $I$ in at most $b$ points.
* Whenever $U$ is safe and $|U|+|U\cap I|>C$, one has $C-|U|\ge t-1$, for an integer $t\ge1$.

In [PackedPrices](PackedPrices.md) take the cleared graph on $R-Z$ in that paper's notation, charge the actual number deleted to $k$, and take the surviving pool. One can use
$$
                  t=1+\max(a,\lceil f(r-1)\rceil).
$$
Indeed $U$ can take the seed in the frozen graph before clearing, with depth $C-|U|$. At fewer than $r$ hits the common price excludes an excess, and otherwise apply it at $r-1$. Without a common price the choice $t=1+C-s(R)$ works at rank $s(R)\le C$.

Let $P\subseteq I$ be safe. Pay to delete $P$ and any further $D\subseteq V(R)-P$. From a sample $S\subseteq I-P$ of size $M$ double every point of $S-D$ in the remainder, using independent twins with complete adjacency along surviving edges. The result is four-clique-free, of order above $n$ if
$$
                   k+|P|+|D|+|D\cap S|<M.                          \tag{1}
$$
Every excess projects to a safe $U$ of $R-P-D$ with $|U|+|U\cap S|>C$. Induced deletion can only make safety more restrictive, so $U$ is safe in $R$ and $|U\cap S|\ge t$. These statements use the supports after the common deletion. If $M<t$, a sample satisfying (1) pays outright.

## 2. The counting test

Choose integers $1\le v\le t\le M$, $1\le h<v$ and $l\ge1$ with
$$
          (l-1)h+v>b,\qquad M>k+(l-1)h .
$$
Start with $n_0=N$. For $0\le i<l-1$ put
$$
             n_{i+1}=\left\lceil (n_i-h)
                              \left(\binom Mv\right)^{-1/(v-h)}\right\rceil .       \tag{2}
$$
Here $\left(\binom Mv\right)^{-1/(v-h)}$ means the reciprocal of the $(v-h)$th root of $\binom Mv$. Suppose $n_i\ge M$ for every $0\le i<l$.

Either there is an order gain, or at some stage $1\le i<l$ there exist a safe $P\subseteq I$ of size $ih$ and a single $M$-subset $S$ of $I-P$ with the following properties.

1. Every $y\in S$ can accompany $P$ individually in $R$.
2. For **every** $D$ satisfying (1), the output has an excess. For every such projected excess $U$, the graph on $U\cap S$ joining endpoints of edges with a common tip in $P$ has independence number at most $v-1$.
3. Each of these edges has another tip in $R-P-D$, outside $U$. Hence a matching of at least $\lceil(t-v+1)/2\rceil$ such edges exists in the same selection with both kinds of actual support.

In particular if no edge within $I$ has both a tip in $I$ and a distinct tip in $R$, an order gain follows. The condition holds in a triangle-free graph. It also allows arbitrarily many triangles of unique support.

**Proof.** Maintain a domain of at least $n_i$ points of $I-P$ individually eligible with $P$, initially all of $I$. Assume no gain. Call a $v$-set in the domain usable if it can accompany $P$ in $R$. If some $M$-sample contains none, keep that sample. In fact one may stop even if no projected excess from any admissible deletion on this sample contains a usable $v$-set. At stage zero an excess always contains one.

Otherwise every $M$-sample contains a usable $v$-set. For domain size $w$, double counting gives at least $\binom wv/\binom Mv$ usable sets. Some $h$-set lies in at least $\binom{w-h}{v-h}/\binom Mv$ of them by averaging incidences. If the remaining parts of these completions have union of size $z$, then
$$
 \frac1{\binom Mv}\le
 \frac{\binom z{v-h}}{\binom{w-h}{v-h}}\le
                     \left(\frac z{w-h}\right)^{v-h}.
$$
Adjoin the $h$-set to $P$ and use that union as next domain. This is (2). At the last stage even one usable set would violate $b$, so a stop is forced.

At a stop, $P$ and $U\cap S$ are individually safe sets and all single additions to $P$ work. The only remaining conflicts are triangles with two sample points and one prefix point. This proves property 2. Since $U$ is intrinsically safe after removing $P,D$, every such pair still has a tip, necessarily outside $U$. The endpoints of a maximal matching cover all edges, proving property 3. No projection from an earlier round has been reused as a final selection.

## 3. Paying for the other tips

For the fixed $P,S$ put $w=M-k-|P|-1$ and $e=t-v+1$. Form the following family of triples outside $P$:
$$
       \{u,v',y\},\quad u,v'\in S,\quad uv'\in E(R),\quad
       N_R(u)\cap N_R(v')\cap P\ne\varnothing,\quad
       y\notin P,\quad y\in N_R(u)\cap N_R(v').
$$
Give points of $S$ price two and all others price one. Every transversal costs **at least $w+1$**, since otherwise deleting it as $D$ destroys all the required supports. Consequently some collection of at least $\lceil(w+1)/6\rceil$ triples is vertex-disjoint off the prefix, by taking a maximal packing. These triples may come from different excesses.

There is also a separate single-selection price. For any admissible $D$, to hit all surviving triples using endpoints in one projected excess $U$ and tips outside $U$, let a further cover delete $A\subseteq U\cap S$ and a set $B$ of tips. Then $|A|$ plus the vertex cover number of the endpoint graph of edges **all of whose surviving tips belong to $B$** is at least $e$. Indeed the other edges are covered by $A$. This distinguishes many pairs sharing one exterior tip from many independent payments. In particular, if every surviving tip is adjacent to at most $L$ selected sample points, $|A|+L|B|\ge e$. The simultaneous matching in Section 2 alone need not have distinct tips.

## 4. Application without the module decomposition

Use the parameter $r$ of [PoolBoundary, Sections 3–4](PoolBoundary.md#3-a-core-with-one-common-price), without requiring it to be a power of two in the test. Its cleared graph is triangle-free and has
$$
 N=r^{4/3+o(1)},\qquad k\le r^{9/8+o(1)},\qquad
 b\le1.41r,\qquad t\ge r.
$$
Here $C\asymp r^{11/10}$ and the seed has size at most $r^{1/40}$. The explicit core estimate improves the last bound to $t=\lfloor1.15r\rfloor$. Indeed at $s$ entrants the old deficit after clearing is at least $a+\min(3s,0.99b_0)-s$. In the first branch no excess is possible even after doubling every entrant. In the other branch $s\le1.41r$ and $b_0=\lfloor2.6r\rfloor$ give the claim.

Take $l=2$, $v=t$, $h=\lceil0.27r\rceil$ and $M=\lceil r^{9/8+1/200}\rceil$. Now $v+h>b$, and by $\binom Mv\le(eM/v)^v$ the second domain has order at least
$$
                  r^{4/3-(1/8+1/200)(1.15/0.88)+o(1)}.
$$
The exponent exceeds $9/8+1/200$. This proves recovery without locating any of the constituent copies of the auxiliary graph. It uses only size, the depth of a possible excess, and absence of the double supports.

## 5. Why the obstruction needs actual surviving tips

Take $s$ disjoint edges $u_i v_i$, a common point $x$ and private points $y_i$. Give each edge both tips $x,y_i$, with no further edges. Take $I$ to consist of $x$ and the endpoints. Use cap $C=2s+1+\lfloor 3s/2\rfloor-1$, $k=0$, prefix $\{x\}$ and all $2s$ endpoints as the sample. The original rank is $2s+1$ since one may take $x$, all private tips and one endpoint per edge. Thus $t=\lfloor3s/2\rfloor$ is allowed. Every endpoint can join the prefix separately, but at most $s$ endpoints can join it together.

After deleting the prefix alone the doubled endpoints give $4s$ points in a safe selection. Even deleting up to $\lfloor s/10\rfloor$ additional points leaves at least $4(s-\lfloor s/10\rfloor)>C$ points from untouched modules for large $s$. Every projected excess has at least $t-s$ whole pairs, each with the actual surviving private tip. Removing the private tips as well makes all intact pairs bare. This is a local obstruction to the extension step at $v=s+1$, with rank slack. It does not claim the global size assumptions or first-failure order.

[Checks](concentrated_copies.py) exercise the counts, the actual twin outputs and the surviving-tip payments. The universal gap remains. Some pools may fail the size recursion, and others may have enough doubly supported edges to stop the extension. No new cap threshold or kernel-verified result is asserted.
