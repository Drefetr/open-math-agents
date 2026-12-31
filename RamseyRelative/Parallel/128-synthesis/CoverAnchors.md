# Paying for independent anchors by a common deletion

There is a way around the induced matching in [PairedAnchors](PairedAnchors.md). It works even when the groups have internal triangles or edges between groups. The cost is a vertex cover in the **host**, chosen after seeing one auxiliary graph. At full credit this gives an order gain at the starting cap whenever the cover costs less than $M(t)-t$ for $t$ groups. An independent transversal of the original maxima need not exist.

## 1. A price on arbitrary groups

Let $H$ be a four-clique-free host of order $N$. Safe sets avoid bare edges and triangles. Use a family of traces $S$ containing all safe sets of $H$, with $p=\max |S|$. One may simply take all safe sets, freezing witnesses in $H$. In the protected-site version below the traces are priced differently.

Choose disjoint groups $T_1,\dots,T_t$, with union $T$. For a deletion $X$ write
$$
 q_X=\max_{S\cap X=\varnothing}
       \left(|S|-|\{i:S\cap T_i\ne\varnothing\}|\right),
 \qquad r=\max_{S\cap T=\varnothing}|S|.
$$
Include the empty trace. Put $\lambda=p-q_\varnothing$, so $0\le\lambda\le t$. Full credit means every trace misses at most $p-|S|$ groups. Equivalently, writing $T_L=\bigcup_{i\in L}T_i$,
$$
 q_X=\max_{L\subseteq[t]}\left(\max_{S\cap(X\cup T_L)=\varnothing}|S|-t+|L|\right).
$$
Take all missed groups for equality. This is the paired price even for partial credit.

Choose any triangle-free $F$ of independence number at most $\beta$ with $t$ independent anchors $a_i$, so $\beta\ge t$. Write $D=F-\{a_i\}$. For each $v\in D$ let $R_v$ be the union of groups whose anchors see $v$. Form the graph
$$
 E_*=\bigcup_{v\in D} E(H[R_v]).
$$
Take any vertex cover $X\subseteq T$ of these edges. One may also take the more conservative cover of $H[T]$.

**Theorem.** At any target $c\ge\beta+q_X$ we can attain
$$
 N-|X|+|F|-t+z,\qquad
 z=\begin{cases}
 c-\beta-r &\text{if } T-X\text{ is independent},\\
 0 &\text{otherwise}.
 \end{cases}                                                    \tag{1}
$$
Here $q_X\ge r$ since $X\subseteq T$. In particular at $c=p$, full credit and $\beta=t$, the gain using a minimum cover of the entire union is at least
$$
                 M(t)-2t+(p-r)-\tau(H[T]).                         \tag{2}
$$
Every extremizer for $M(\beta)=R(3,\beta+1)-1$ supplies the independent anchors, since otherwise adding an isolated vertex increases order.

**Proof.** Delete $X$, install $D$, and join $v$ to $R_v-X$. Add $z$ independent extra vertices seeing exactly $T-X$ and no new vertices. All rows are independent, and adjacent new vertices have disjoint rows by triangle-freeness of $F$. All new edges are bare. The host part $S$ of a safe selection was safe before deletion. If no extra vertex is selected, its selected vertices in $D$ extend in $F$ by every anchor of a group met by $S$, all at once. This bounds the total by $\beta+q_X$. Otherwise $S$ avoids $T$, so the total is at most $r+\beta+z$. This proves (1). The extra vertices use the full-row argument of [ReturnSlots](ReturnSlots.md).

For [protected sites](ProtectedSites.md) take $N=n-k-|Z|+|A|$, all groups and $X$ inside $A$, and $H[T]$ given by $(B\cup Q)[T]$. Use traces of weight $|U|+|K|$ with $U$ an old safe set avoiding $Z$ and $K$ independent in $Q$ among the sites repeating labels of $U$. Test group hits and avoidance on $K$. These traces need not literally contain every safe set. Instead, for each selected part in $D$, apply the simultaneous subset bound $P$ to the sites outside $X$ and all selected rows. Its maximizing trace avoids exactly the required deletions, so the same extension proof works. With extras use $P(A-T)$. This requires protection at every size used.

## 2. Comparison across auxiliary caps

Consider the paired proposal of [AnchorDominance](AnchorDominance.md) with $d=|F_0|-2t$, auxiliary cap $b$, $q=q_\varnothing$ and $c=b+q\le C$. For **every** $t\le\beta\le b$ choose an extremizer of cap $\beta$ and a cover as above. Put $c'=\beta+q_X$ and compute $z$ at $c'$. At a least failure of maximum order $n=L(C)$ use $B_C=0$, $B_x=n-M(x)$ for $x<C$. If the paired test strictly improves on this alternative, necessarily
$$
 \boxed{\quad |X|> M(\beta)-t+z-d+B_{c'}-B_c .\quad}                \tag{3}
$$
Indeed the two order scores are $N+d+B_c$ and $N-|X|+M(\beta)-t+z+B_{c'}$. Either score above $n$ contradicts extremality or smaller-cap comparison.

In particular for a minimum cover of the entire union, write $\Delta_h(x)=M(x)-M(x-h)$ and $a=q-q_X$. Since $d\le M(b)-2t$, (3) requires
$$
 \tau(H[T])> t+q_X-r+
       \max_{0\le h\le b-t}\{\Delta_{h+a}(c)-\Delta_h(b)\}.          \tag{4}
$$
The same cover works throughout. This includes $h=0$ and uses no monotonicity of jumps. If the paired groups are anticomplete stars, one centre apiece suffices, so the paired test is always dominated. In general a competitive proposal requires more than one cover vertex per group on average, even when its repeated-label price survives every deletion of a minimum cover.

## 3. A consequence in the original graph

Take $H=G$ of maximum order at cap $C$, with actual safe sets and $p=C$. For any full-credit family, **every subfamily** also has full credit. Thus for each nonempty index set $J$, putting $j=|J|$ and $u_J=C-\max_{S\cap T_J=\varnothing}|S|$, (2) forces
$$
              \tau(G[T_J])\ge M(j)-2j+u_J\ge M(j)-j.               \tag{5}
$$
No induced matching, protected copies or smaller-cap comparison is required. If marks were minimized and the cover touches a marked edge, equality in the first inequality is impossible for that minimum cover. The construction adds only bare edges.

For pairwise anticomplete groups with cover costs ordered $v_1\le\cdots\le v_t$, one gets $\sum_{i\le j}v_i\ge M(j)-j$ for every $j$. Thus bounded internal cover costs exclude arbitrarily many such groups by the unbounded Ramsey ratio proved in [ReturnSlots](ReturnSlots.md). More generally, for any partition into blocks one may use a disjoint union of Ramsey graphs of the block sizes, ignoring **all** between-block edges in the cover. With no extras the sum of the individual gains must be nonpositive even for a common preliminary deletion, up to its order cost, provided the surviving traces still have full credit at cap $C$.

## 4. Separation and limit

Take $t$ disjoint doubled pentagons as in [PairedAnchors](PairedAnchors.md), each vertex replaced by two independent twins. In each module use one twin at each of three consecutive positions as a group. The omitted positions are adjacent, so every maximum takes a group member. Omitting the group costs exactly one rank. Additivity gives full credit at $p=4t$ and $r=3t$. No independent set meets every maximum, since in each pentagon the complement of an independent set contains an independent pair.

Delete the middle site of each group. The remaining group vertices are independent and (2) gains $M(t)-2t\ge\lfloor t/2\rfloor$ by disjoint pentagons and edges. In contrast a paired proposal using auxiliary cap $t$ retains no vertices. Any remaining vertex would miss at least one end of every reserved edge, extending to an independent set of size $t+1$. Thus the cover move genuinely improves this interface at unchanged cap. The example is below first-failure order.

The unresolved issue is finding enough groups in a maximum-order graph. Even a family with full credit can have large cover cost. For example in a disjoint union of ordinary triangle-free Ramsey extremizers with cap at least two, take each entire component as a group. Full credit holds, but the union cover cost is the sum of their orders minus the sum of their caps. This example illustrates the cost only and need not be extremal at the summed cap. Neither (4) nor (5) excludes all unbalanced proposals or settles the comparison.

[Checks](cover_anchors.py) exercise the construction, repricing and the selective cover on actual graphs. The proof is symbolic.
