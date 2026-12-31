# Balanced ownership requests at the deletion price

The price is **additive**. If each excess supplies a matching of $h$ missing contacts and the unused surplus is $q$, then at every assignment one can switch a matching of size at least
$$
                              H=q+h-1.
$$
There is a cyclic sequence of such matchings. Each bit is requested equally often in its two directions. This gives a static recovery test using opposite demands, even if the responses in [ResponseLoads](ResponseLoads.md) are numerous. The matching count is sharp for the underlying transversal argument.

## 1. One graph per assignment

Use the [cleaned template](ContactOwnership.md). The old remainder $R$ of order $n-k$ and safe rank at most $C-a$ gets $k+p$ sites in a triangle-free graph $Q$. Each starting row is a label neighbourhood in $R$. At each old point the users induce isolates and a matching. Isolates keep the point, and each bit $(x,ij)$ assigns $x$ to one end of a matching edge $ij$. Safety excludes triangles and bare edges. An exact live event $(U,J)$ consists of a safe old selection and independent sites of total size $C+1$ passing the [retained-row tests](ExactSwitches.md).

Pay a fixed set $Z$ of old vertices and sites with $q=p-|Z|>0$. Keep the rows intact until the end and count only events avoiding $Z$. At maximum order $n=L(C)$ every assignment has live-event transversal number at least $q$. Indeed any cheaper further deletion leaves order above $n$, and an intrinsic excess survives as an excess before deletion.

At a selected site $i$ an original blocker on $U$ is a bare neighbour in $U$ or an adjacent pair of starting contacts in $U$. Every such blocker misses some contact $x$ assigned to a rival $j$. Call $xi$ a request towards $i$ on bit $(x,ij)$. Both $x$ and $i$ belong to the event. The rival is unique for this incidence.

Use any rule retaining some requests per live event, possibly depending on the assignment. Require a matching of size $h\ge1$ between old points and requesting sites **within each event**. For example with at least $r$ blocked sites and at most $L$ users per point one may use $h=\lceil r/L\rceil$ by choosing one missing point per blocked site. In fact $\lfloor L/2\rfloor$ suffices in the denominator when $L\ge2$, since each request uses a distinct pair at its point. The [expensive-set payment](CommonCentre.md#1-common-centre) is one way to ensure the blocked-site hypothesis. A request need not kill its event alone.

**Matching theorem.** Take the union of the retained requests at one assignment. If a vertex cover has size less than $H$, pay for up to $q-1$ of its vertices. The residual cover has fewer than $h$ vertices. No avoiding event can remain, since it would supply $h$ disjoint edges avoiding the paid vertices. This gives an order gain after physical deletion. Otherwise bipartite matching and cover duality supplies $H$ disjoint requests. Each has a witness at that very assignment. The matching separates old points and targets, with no constraint on repeated rivals.

More generally it suffices that at every assignment the sublist supplying $h$ requests has transversal number at least $q$. This version gives the matching conclusion only. To infer an order gain from a cheap cover one must account for the omitted events.

## 2. Balancing opposite directions

Assume there is no gain. Choose a matching of size exactly $H$ at each assignment and give every matched old point to its requesting site along the specified bit. These bits are distinct. Iterate until an assignment repeats and keep the cycle. No decrease of live count is assumed.

A bit switched on the cycle alternates directions, hence each direction has the same frequency $f_{x,ij}$ per step. Let $D$ consist of bits admitting requests in both directions somewhere. On this static set we have
$$
 \boxed{\quad \sum_{D} f_{x,ij}=H/2,\qquad
  \sum_{ij:(x,ij)\in D} f_{x,ij}\le1/2,\qquad
  \sum_{(x,ij)\in D:\ v\in\{i,j\}} f_{x,ij}\le1
       \quad\text{at each site }v.\quad}
$$
In the last sum take all bits incident to the specified site. Indeed an old point is switched at most once per step counting both directions. A site is a target at most once per step. Thus the flows come from a distribution on actual simultaneous matchings, even though their witnessing excesses may differ.

One can first fix any bits having requests in at most one direction in the current face, giving the point to the requesting endpoint if there is one. Repeat on the smaller face. Use a fixed request rule throughout, simply restricting its assignment domain. No fixed bit is ever requested there. All proofs still work on this face, including the within-event matching. If the face becomes a singleton the matching theorem already forces a gain. More sharply, one can restrict to bits occurring in some size-$H$ request matching when doing the directional test, since the iteration needs only such matchings.

**Order test.** On the resulting $D$ put nonnegative prices $u_x,v_i$ satisfying $u_x+v_i+v_j\ge1$ on every bit. Then
$$
                      \sum_x u_x+2\sum_i v_i\ge H.                     \tag{1}
$$
Multiply by $2f$ and sum. A smaller bill refutes maximum order. An overestimate of the remaining bit set suffices for a successful test.

## 3. Pricing the safety of a cover

Let $W$ hit all triples $\{x,i,j\}$ of the remaining bits, using only unpaid vertices. Use the ordinary peeling rule, or the matching-specific rule with the qualification below. Orient every free bit with $x\notin W$ towards an endpoint **outside** $W$ whenever possible. This is possible independently, and its losing endpoint is in $W$. Thus every request meets $W$ at its old point or its **target**. If both endpoints are in $W$ either choice works. For matching-specific peeling this conclusion only holds for requests in size-$H$ matchings, so use ordinary peeling for the following argument.

In this one installed graph $G_*$, keep conflicts frozen. Write $w=|W|$. The matching theorem gives $w\ge H$. For every $A\subseteq W$ of size $w-q+1$, pay for $W-A$. An exact event avoiding the payment exists, and its $h$ disjoint requests force at least $h$ vertices of $A$ into that event. Hence
$$
      \min_{A\subseteq W,\ |A|=w-q+1} s_{G_*}(A)\ge h,              \tag{2}
$$
where the rank counts subsets avoiding original installed bare edges and triangles. The same argument works for any cover of the request graph at a fixed assignment. It also works under the sublist hypothesis.

Put $g=w-H$. **Every subset of $W$ of size at most $h+g$ has its internal frozen conflicts hit by at most $g$ vertices.** Extend it to an $A$ in (2) and omit the complement of an $h$-point safe selection there. In particular $g+1$ disjoint conflicts on at most $h+g$ vertices suffice for recovery under the full-list hypothesis. At equality every $h$-subset is contained in an actual excess. Thus for $h\ge2$ the site part is independent and for $h\ge3$ the whole cover is safe. This last conclusion does not require that one excess contain all of $W$.

For example if $h\ge3$ and $g=0$, an old bare edge or old triangle inside $W$ alone defeats that proposed obstruction. These conflicts persist through every installation. For larger $g$, a matching of $g+1$ template edges in the cover suffices whenever $h\ge g+2$. Neither test requires counting the responses that can be born by individual switches.

## 4. Sharpness and the remaining gap

Use $s$ disjoint old bare edges $x_i y_i$ and $s$ independent template edges, both sites of edge $i$ labelled $y_i$. Take $C=s+a$ with $1\le a<s$. Each bit assigns $x_i$ to one site. Consider just the live sublist where every selected site is the loser of its bit and its $x_i$ belongs to the old selection. Such choices are safe for safe old parts. Every member supplies at least $h=a+1$ disjoint requests.

The sublist has transversal number $q=s-a$ at every assignment. For fewer than $q$ deletions let $b$ old pairs be completely deleted. Take one surviving point per remaining pair, preferring $x_i$. At least $s-|Y|+b$ indices still have both $x_i$ and the losing site when the deletion is $Y$, since the $b$ fully deleted pairs each consume an extra deletion. This suffices for $a+1+b$ sites. Conversely deleting $s-a$ losing sites hits the sublist. Thus $H=s$ exactly. All bits switch each step, producing a two-cycle and equality in (1) by pricing each old $x_i$ at one.

This tests the transversal version on actual excesses. Other events can have no requests. The graph is below Ramsey order. In particular the example does not rule out using the original extremal graph to force a cheaper price or eliminate all balanced cycles. A bound on the opposite demands in that graph remains needed.

[Checks](balanced_requests.py) verify the sharp control and the frozen-conflict test at positive slack.
