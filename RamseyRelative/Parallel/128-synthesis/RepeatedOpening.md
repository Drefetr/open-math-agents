# One pivot partition across disjoint near-maxima

[FixedBatches](FixedBatches.md) resampled the pivots at each round. Here we keep even the group memberships fixed. A stalled selection has a cheap physical deletion that prevents its reuse and destroys a matching of edges. The matching is charged only once over the entire construction. This gives a finite smaller-cap test on **arbitrary** anticomplete blocks and a repeated packing theorem on sparse links. In the general case we isolate the expense of direct triangles, separately from the edges between blockers.

## 1. A common account for all attempts

Let $G$ be four-clique-free at safe cap $C$, with $n$ vertices. Original safety excludes triangles and edges without a common neighbour. Fix $b$ disjoint nonempty blocks of at most $a$ vertices each, with no edges between blocks. There is no condition inside a block. Write $W$ for their union. Start by deleting $W$ and any additional $Y$ disjoint from it. In $H_0=G-(W\cup Y)$ form the following two lists of **distinct edges**.

* $E_1$ contains $uv$ when some $x\in W$ tips $uv$ in $G$.
* $E_2$ contains $uv$ when $xuvy$ is a path in $G$ for distinct $x,y$ in the same block.

Omit edges already bare in $H_0$ from both lists. Put $e=|E_1\cup E_2|$. A useful input bound for $|E_1|$ is the sum of triangle counts at the pivots, even when several pivots tip the same edge. For $E_2$ the paths need not be induced.

Take $16\mid b$, $j=b/16\le C$, and positive integers $q,R$ with $64a q\le b$. Put $B_j=n-M(C-j)$ where $M$ denotes triangle-free Ramsey order. Suppose the smaller-cap comparison holds. If
$$
 |W|+|Y|+R(C+a^2 q)+a^2(q-1)\left\lfloor 8e/b\right\rfloor < B_j,       \tag{1}
$$
then one can take $R$ disjoint intrinsic near-maxima in successively smaller remainders, each of size at least $C-j+1$. For each of these selections $q$ different whole blocks have complete blocking certificates. All their supports are disjoint outside $W$, also between rounds. The selections avoid all other rounds' supports. If $r=\lfloor Rq/b\rfloor\ge1$, at least $b/2$ of the **same blocks** each occur on at least $r$ different selections.

A certificate for a block against $T$ chooses for each of its vertices a blocker in $T$, either an original bare neighbour or two points forming an original triangle with that vertex. The support includes the union of the chosen points and a surviving tip outside $T$ for **every** edge of that union. Thus the witness stays intrinsically safe on its own support. There are at most $2a$ witness points and $a^2$ tips, since a triangle-free graph on $2a$ or fewer vertices has at most $a^2$ edges. Within a block reuse is allowed. All blocking statements are in the original graph.

## 2. The step that pays for failure

In a current induced remainder $H$ of order greater than $M(C-j)$, absence of an intrinsic $T$ of size at least $C-j+1$ is already a smaller-cap contradiction. Choose any such $T$. Request any list of at least $b/2$ blocks. Greedily pack certificates for distinct requested blocks with supports disjoint between them. At $q$ successes pay for $T$ and the assigned tips, remove them and finish the round.

Otherwise let $Q$ be the used points in $T$ and $D$ the used tips at a maximal stalled packing. **Delete only $D$**, at cost at most $a^2(q-1)$. The reason this suffices is the following matching statement.

There are $b/8$ disjoint edges of $T-Q$, each from a different unused requested block, each in $E_1\cup E_2$, and each with every current tip in $D$. To see this, after finding $i<b/8$ such edges, temporarily remove just their endpoints and $Q$ from $T$, and skip their blocks and the packed blocks. At most
$$
                         j-1+|Q|+2i
$$
blocks have an insertible vertex against this shortened set in $G$. Otherwise one point from each inserts simultaneously by anticompleteness and exceeds the cap. Including skipped blocks, the count is at most $j-1+2aq+3i+q<b/2$ since $(2a+1)q\le3b/64$ and $3i<3b/8$.

In a remaining block choose one blocker of every vertex against the shortened set. Some edge among those witness points has no tip in $H-D$, or the block would extend the stalled packing. Its tips in $H$ are nonempty by intrinsic safety. If it lies inside a blocker it belongs to $E_1$, otherwise the two different pivots give the path for $E_2$. This proves the matching claim. No tip is required to belong to the selection.

After deleting $D$ each matching edge is bare. No later intrinsic selection can contain both endpoints, even if a subsequent deletion removes an endpoint. Thus each stall consumes $b/8$ fresh edges, and its selection differs from every later selection by at least $b/8$ omitted points. There are at most $\lfloor 8e/b\rfloor$ stalls. This argument uses actual simultaneous tips and does not count a tip separately for each of its edges.

For balancing, until the desired number of blocks have reached $r$ assignments, request only unfinished blocks. If this many never finish, all $Rq$ assignments count toward quotas and fewer than $br$ are made, impossible. Once enough finish, request all blocks. The price in (1) covers the entire execution. A stall with $D$ empty is impossible. In particular for $q=1$ there is no stall charge.

## 3. The path cost for a fixed partition

Suppose now $n>M(C)$ at a least failure. Write $l=\log C$. Then $n=\Theta(C^2/l)$, degrees are at most $C$ and $B_j>M(j)$ by [the order bounds](RainbowReturns.md#3-a-robust-core-on-the-same-near-maxima). In any prescribed region of at least $\delta n$ vertices, and for fixed group size $a\ge1$, one can choose a single independent $W$ of $p=ab=\Theta_\delta(C/l)$ points, $16\mid b$, and a partition with
$$
                         |E_2|=O_{\delta,a}(C^2).                    \tag{2}
$$
Indeed sample in the region at rate $\lambda/C$ with small fixed $\lambda$. The expected number selected is at least $\delta n\lambda/C$, and the expected number of internal edges at most $n\lambda^2/(2C)$. The expected number of ordered simple paths of length three with sampled endpoints is at most $nC^3(\lambda/C)^2$. By concentration of order and Markov's inequality for the two bills, one can delete one endpoint per internal edge and trim to the stated $p$ with $O_\delta(nC)$ such paths. A uniform partition groups two distinct endpoints together with probability $(a-1)/(p-1)$. Taking at most the mean gives (2). The partition is fixed before any selection.

Here are two consequences with $Y=\varnothing$.

**Sparse links.** Suppose every vertex of the region is in at most $CL$ original triangles, $L\ge0$. With sufficiently small constants depending on $\delta,a$, take
$$
      R=\lfloor c C/l^3\rfloor,\qquad
      q=\max\left(1,\left\lfloor\frac{c C}{l^3(L+l)}\right\rfloor\right).
$$
Indeed $B_j=\Omega_{\delta,a}(C^2/l^3)$, $e/b=O_{\delta,a}(C(L+l))$ and $q=o(b)$. Thus (1) holds. For instance if $L=O(l)$ we get $\Omega(C/l^4)$ groups per selection and $\Omega(C/l^6)$ repetitions on a positive fraction of the groups. This includes dense regions of vertices having only bare incident edges, regardless of supported edges between their neighbours.

**Unrestricted links.** Keep $R$ as above, choose any $2\le q\le cC/l^4$, and allow at most
$$
                 S=\lfloor c' C^2/(q l^3)\rfloor
$$
stalls, with $c'$ fixed small and $c$ sufficiently small relative to $c'$. The entire bill $p+R(C+a^2q)+Sa^2(q-1)$ is below $B_j$. Either the balanced conclusion holds, or we reach $S$ stalls. Classify matched edges by how they were found within their assigned block, using type $E_1$ only for an edge inside one of its blockers and type $E_2$ for an edge between blockers. In the latter case all but at most $16|E_2|/b=O_{\delta,a}(C l)$ stalls can supply at least $b/16$ matching edges of type $E_1$ (charge every other stall at least $b/16$ fresh edges of $E_2$). Thus at least half the stalls do so. On each such selection there are $b/16$ distinct blocks with pivots $x$ and matching edges $uv$ forming original triangles $xuv$. Every surviving tip of $uv$ lies in the same paid set $D$ of at most $a^2(q-1)$ points. Each such tip gives an induced diamond with $x$ by four-clique exclusion. These paid sets are disjoint across stalls. The selections need not be disjoint, but each earlier one loses at least $b/8$ points against every later one.

**Where the original tips went.** In the same sampling step for (2) one can require
$$
             \sum_{uv\in E_1}\frac{1}{d_G(uv)}=O_\delta(n),\qquad
             d_G(uv)=|N_G(u)\cap N_G(v)|,
$$
and at most $\lceil10\log n\rceil$ neighbours in $W$ at every vertex. Indeed the chance an edge has a sampled tip is at most $(\lambda/C)d_G(uv)$, so the expected reciprocal sum is $O(n)$. Increase the constant in the Markov bounds to allow both tests. The neighbourhood bound follows by the binomial tail $n(e\lambda/\lceil10\log n\rceil)^{\lceil10\log n\rceil}=o(1)$, where $e$ here denotes Euler's number. Both bounds persist under thinning and are independent of the partition.

In the stall alternative, choose a small constant $\xi>0$ and set $d_*=\xi C/(q l^3)$. Among all charged edges of type $E_1$ fewer than $Sb/64$ have $d_G(uv)<d_*$ by the reciprocal bound. Thus on at least $S/4$ selections at least $b/32$ of the direct matching edges each had at least $d_*$ original tips. If $d_*\ge 4(\lceil10\log n\rceil+a^2 q)$, at least $d_*/2$ of those tips per edge were physically paid **strictly earlier**, outside $W$. This uses $Y=\varnothing$ and counts all current tips in $D$. The tips across different edges can coincide. In particular the large-support case requires a history of earlier purchases, not just a large supply of diamonds at the final step.

For constant $q\ge2$ failure therefore forces $\Omega(C^2/l^3)$ such separated selections and $\Omega(C^3/l^4)$ distinct spine edges across them with pivots in **one fixed** $W$. The alternative concerns survival under the specified budget. It is not a proof that this many diamonds are impossible.

## 4. A regression for the stall payment

Take $p$ disjoint edges $u_i v_i$, give each a private tip $x_i$ and all of them one further tip $z$. Open the independent $x_i$ in any equal groups. All spine endpoints form an intrinsic safe set of size $2p$. The original cap is $2p+1$, attained with all tips and one endpoint per edge. Indeed with $z$ selected each edge contributes at most one endpoint and its private tip, and without $z$ each private triangle contributes at most two vertices. On the endpoint selection every full certificate needs $z$. Paying that one point drops the intrinsic exterior cap to $p$, because all the spine edges become bare simultaneously. The control lies below first-failure order.

The [checks](repeated_opening.py) verify the step against actual induced remainders and the common-tip control. The general obstruction left here is direct triangular blocking through successive small sets of surviving tips.
