# Joint witnesses for critical triangles

**Main result.** A failed matching between a joint witness and a new private witness produces a larger joint witness in the same graph. This holds after any simultaneous choice of which old constraints to keep. For a maximal family the matching must work in every projection. The same witness gives a Ramsey order bound with one unit of rank deducted per triangle touched, and yields many safe alternatives to its representatives.

## 1. A common relaxation with an exact comparison target

Take a minimum-marked first failure $G$, of order $n=M(C)+1$ with $M(c)=R(3,c+1)-1$ and $M(0)=0$. Use the [smaller-cap comparison](StructuralGuide.md). Keep every original bare pair $B$. Choose once an inclusion-minimal subfamily $\mathcal F$ of the original triangles for which the system
$$
                             \mathcal H=B\cup\mathcal F
$$
has independence number at most $C$. Write $s$ for independence number in this system, restricted to the indicated vertices. Original safety implies independence in this system. The reverse implication can fail.

Three facts give the reduction its force.

1. $s(V)=C$, and $\mathcal F$ is nonempty since $B$ is triangle-free at Ramsey order. For each $f\in\mathcal F$ there is a set $W_f$ of size $C+1$ containing exactly the constraint $f$. Indeed deleting $f$ raises rank, by at most one. The three choices $W_f-x$ for $x\in f$ are simultaneous tops.
2. Every marked edge of $G$ still belongs to a retained triangle. Otherwise erasing that edge preserves all retained triangles and all bare edges, so every safe set of the new graph is independent in $\mathcal H$. This contradicts minimum markedness. Thus the pairs lying in constraints recover exactly $E(G)$. In particular every projected matching below uses actual contacts. A triangle whose three edges are present need not itself be retained.
3. For any $D$ with $s(D)=a<C$, $|D|\le M(a)$. Intrinsic safety in $G[D]$ implies original safety and hence independence in $\mathcal H$. Conversely **one independent set of size $C+1$ in the relaxation already contradicts the choice of the relaxation**, even if it contains an omitted triangle. This is a proof by contradiction under the first-failure hypothesis.

This also works with the unthinned original constraints whenever the private witnesses used below exist. No witness in the relaxation is asserted to survive an edge erasure.

## 2. The simultaneous gain formula

For $P\subseteq\mathcal F$ let $g(P)=\alpha(\mathcal H-P)-C$, deleting constraints only. Then
$$
  g(P)=|P|\quad\Longleftrightarrow\quad
  \exists W,\quad |W|=C+|P|,\quad \mathcal H[W]=P.                 \tag{1}
$$
Here $\mathcal H[W]$ denotes the list of constraints contained in $W$. Indeed, from any selection counted on the left, removing one vertex per present constraint suffices to get back to rank at most $C$. Equality requires all of $P$ to occur and they must be vertex-disjoint, since a shared point saves one removal. The reverse implication follows from the same bound. Call such a $W$ a joint witness. Every choice of a point from each triangle to omit leaves a top. Every subfamily has a joint witness by omitting one point per unwanted triangle.

For example, if $q$ is the largest size in (1), there are $3^q$ distinct tops on one set of $C+q$ vertices, $2q\le C$, and $q\ge1$. For an inclusion-maximal $P$ the rank of $\mathcal H-P$ is unchanged on deleting any one further triangle. This statement alone gives no corresponding equality on deleting two.

## 3. Merge or match, for all subfamilies

Fix one joint witness $W$ for $P$, a triangle $f\in\mathcal F-P$, and **any** private witness $W_f$. Set
$$
                 A=W-W_f,\qquad D=W_f-W,\qquad I=W\cap W_f.
$$
For every constraint contained in the union but in neither witness, choose any one pair in that constraint crossing $A,D$. Such a pair exists even if a third vertex lies in $I$. Let $J$ be the resulting bipartite graph. Make these choices just once.

For any $Q\subseteq P$ remove from $A$ one vertex per triangle of $P-Q$, choosing each in $A$ (possible since $W_f$ contains no old constraint). Call the removed set $L$. Then
$$
 |D|-\nu(J[A-L,D])\in\{0,1\},\qquad
 |D|-\nu(J[A-L,D])=1\ \Longrightarrow\
                 g(Q\cup\{f\})=|Q|+1 .                          \tag{2}
$$

**Proof.** Write $\delta$ for the matching shortfall. Remove $L$ and a minimum vertex cover of the remaining projected graph from the union. By Koenig's theorem the remaining size is
$$
 |W|+|D|-|L|-(|D|-\delta)=C+|Q|+\delta.
$$
Every mixed constraint was hit, either in $L$ or by the cover. Only $Q$ and $f$ can remain. Now (1) bounds $\delta$ by one and proves the implication. In particular the operation actually constructs the new witness. It need not preserve a triangle of $P-Q$.

**Consequences.** For inclusion-maximal $P$ every projection saturates $D$ into $A$ without omissions. More generally, whenever $Q$ cannot coexist with $f$, every indicated deletion works in every projection. For instance if $f$ meets an old triangle $e$, take $Q=\{e\}$. The two remaining shores then have equal size and admit a perfect matching after *every* choice of the other omissions. For fixed $Q$ the universal Hall test in this projection is exactly
$$
 |N_J(X)|-\#\{e\in P-Q:e\cap N_J(X)\ne\varnothing\}\ge |X|
                    \qquad(X\subseteq D).                       \tag{3}
$$
The count is the maximum number of distinct neighbours removable at once, since the old triangles are disjoint. A violated inequality supplies the deletions and the merge in (2). A successful matching alone does not exclude a different joint witness.

## 4. Ramsey order prices all contacts of the same witness

For $X\subseteq W$ put $h(X)=|\{e\in P:e\cap X\ne\varnothing\}|$ and
$$
 O_X=\{z\notin W:N_G(z)\cap W\subseteq X\},\qquad r(X)=|X|-h(X).
$$
For any independent $Y\subseteq V-W$ in $\mathcal H$, project every mixed constraint between $Y$ and $W$ to any crossing pair as above. Then
$$
             |N_J(Y')|-h(N_J(Y'))\ge |Y'|\qquad(Y'\subseteq Y).    \tag{4}
$$
Indeed omit one point of every triangle in $P$, obtaining a top. Any subset of $Y$ can replace its projected neighbours in this top, so Hall holds after every omission. Minimize the remaining neighbourhood as in (3). Conversely (4) suffices for a matching after every omission. It does not assert a common matching avoiding all omission choices.

Consequently $s(O_X)\le r(X)$ by (4) and monotonicity of $r$. Whenever $r(X)<C$,
$$
                       |O_X|\le M(r(X)).                         \tag{5}
$$
Equivalently, for $K=W-X$ with $b=|K|-\#\{e\in P:e\subseteq K\}>0$, at least
$$
                       M(C)+1-|W|-M(C-b)
$$
exterior points touch $K$. This counts a chosen pair of vertices of a retained triangle at its full value two. All choices use one graph, including the exterior witnesses of the original marks.

There is a further restriction for maximal $P$. Each exterior point $z$ belongs to at least two constraints inside $W+z$, unless the only constraint there containing $z$ is a bare pair disjoint from all of $P$. In fact no constraint through $z$ would contradict the cap. A unique one meeting an old triangle could be hit for free when omitting from that triangle. A unique disjoint triple would enlarge $P$ by (1).

## 5. Many original alternatives, with no completion assumption

For any positive integers $a\le C$ and $j$ satisfying
$$
                    n-(C+|P|)-(j-1)a>M(a-1),                    \tag{6}
$$
one can choose $j$ pairwise disjoint **originally safe** exterior sets of size $a$. At each step the induced remainder has intrinsic rank at least $a$ by smaller-cap comparison. Take any $a$ of a maximum and continue. Thus for every choice of one omission per triangle the remaining $C$ positions admit $j$ matchings, one to each set, saturating all the exterior sets by (4). These matchings are edge-disjoint and may reuse positions. Each separately supplies $a$ safe alternatives in distinct classes. The original $W$ contains no bare pair, so with any such matching the bare graph plus the matching is triangle-free and $W$ stays independent. Unused vertices may be singletons. No simultaneous full pairing or safe mixing between different sets is inferred.

### Several exterior triangles at once

The same projection works for any bare-independent exterior $Y$, including an independent selection in a comparison containing $B$. Write $R=\mathcal H[Y]$, now possibly many triangles. For $X\subseteq W$ put $P_0(X)=\{e\in P:e\cap X=\varnothing\}$. Then for $X=N_J(Y)$,
$$
 |Y|\le r(X)+g(P_0(X)\cup R)-|P_0(X)|.                            \tag{7}
$$
Indeed $(W-X)\cup Y$ contains exactly the constraints $P_0(X)\cup R$. Compare its order with the rank after deleting them. This proves (7) since $|P_0(X)|=|P|-h(X)$. The same inequality holds for each subset of $Y$ with its own neighbourhood and internal triangles, using the same projection. It holds also for a larger $X$ covering all those projected contacts by the same proof.

The last two terms in (7) give a nonnegative additional allowance at most $|R|$. Equality with that upper limit requires a joint witness for **all** of $P_0(X)\cup R$. Thus, for example, a single exterior constraint incompatible with the untouched family gives no additional allowance. If the order of the exterior selection exceeds $r(X)+|R|-1$, then $(W-X)\cup Y$ itself witnesses the merger. This conclusion is stronger than paying for the triangles independently.

## 6. Limits

The relaxation is global and fixed. It supplies private triangle witnesses and all smaller-cap order bounds, without making an unretained triangle disappear from $G$. The new obstruction is a maximal family in (1) satisfying the robust matching requirements (2)-(4) and the order prices (5)-(6). The argument does not bound the size of this family strongly enough to force a contradiction, or show that its alternatives decode to a larger independent selection. [Checks](joint_witnesses.py) exercise the formula and both outcomes of the merger on small controls. The proofs are on paper.
