# How far the two-endpoint replacement can go

The 13-point gain of [54 §§1–2](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md) is sharp for the following **restricted proof rule**. This is a finite lemma, with an independent-set enumeration in [profiles.js](profiles.js) and its actual [output](Profiles.txt). It does not bound the Ramsey difference from above.

Expose an edge and keep its exterior. The rule uses a triangle-free site graph $L$ with disjoint independent classes $P,Q$ carrying the endpoint rows and remaining sites $W$. For a gain of at most $h$ in independence it imposes
$$
 \alpha(W)\le h,\qquad
 \alpha(W\cup P),\alpha(W\cup Q)\le h+1,\qquad
 \alpha(L)\le h+2.
$$
These are the tests obtained by allowing zero refill when both endpoint rows are met, one when just one is met, and at most two in total. Even if other row restrictions are also imposed we will use only these tests. An argument that particular exterior traces cannot occur, that some $W$ sites must be blocked, or that three old vertices can sometimes be recovered may bypass them.

**Bound.** The maximum possible orders under these tests are at most $6,10,15$ for $h=1,2,3$ respectively. Consequently the net order gains are at most $4,8,13$. At $h=3$ the bound is attained by 54. In particular one cannot obtain fourteen by simply optimising those four independence tests. The conditional sixteen-site construction in 54 §7 has a different refill guarantee.

## Exhaustion proof

Both classes have size at most $h+1$. For $h=1$, $W$ is a clique of order at most two. For $h=2$, $W$ has at most five vertices. In a triangle-free graph on six vertices the neighbours of a vertex of degree at least three suffice for an independent triple, or three non-neighbours of a lower degree vertex contain a nonadjacent pair. At order five and cap two all degrees are two by the same neighbour and non-neighbour bounds, giving the pentagon.

At $h=3$ all degrees inside $W$ are at most three and there are at most five non-neighbours per vertex. Nine vertices would require a cubic graph on odd order. To beat the claimed bounds for $h=2,3$ now requires the maximum body sizes five and eight, respectively, and **both** class sizes $h+1$.

For an eight-vertex body every degree is two or three. If a degree-two point exists, expose it and its two independent neighbours. Its non-neighbours induce the pentagon. Each neighbour sees one or two independent pentagon vertices. Otherwise the graph is cubic. Expose a point and its three independent neighbours. Each neighbour sees two of the remaining four vertices, which therefore induce $(12-6)/2=3$ edges. They are triangle-free with no independent triple, so form a four-vertex path. These two constructions cover every body up to relabelling.

For each body the program enumerates the possible neighbourhoods in the pentagon or path of the exposed neighbours, in sorted order with repetition, and filters degrees and independence. For $h=2$ the body is just the pentagon. For each resulting body enumerate a sorted list of $h+1$ independent neighbourhoods in $W$ for $P$, allowing repetitions and the empty set. To prune a prefix test every subset $I$ using its newest point against
$$
 |I|+\alpha(W-N(I))\le h+1 .
$$
This is necessary even in any longer list, and sufficient for the single-class condition when the list is complete. The same lists suffice independently for $Q$.

Finally join **every** cross pair whose neighbourhoods in $W$ are disjoint. Any other cross pair would make a triangle, and adding all allowed pairs makes none since each class is independent. This maximally joined graph minimises independence for those two lists. For each compatible pair of subsets from the two lists, add to their size the independence of the remaining body. The program finds a value at least $h+3$ for every pair of lists. The independence table for any induced subgraph is calculated by branching on exclusion or inclusion of its least vertex.

At $h=2$ no single class works on the pentagon. At $h=3$ there are 11 labelled body representatives in this enumeration (duplicates up to isomorphism permitted), five admitting classes, ten single-class lists in total, and twenty joint pairs to reject. The computation proves a limit on this particular local rule. It leaves open both a nine-point two-step comparison and the unrestricted fourteen-point three-step comparison.
