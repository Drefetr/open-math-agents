# A joint price after removing all two-part triangles

[ActiveTipPrices](ActiveTipPrices.md) tests both directions between large disjoint safe sets. Pair tests alone can all pass at order $M(C)+1$ and maximum degree at most $C$, even with growing bare degree into each full part. The full cap forces many additional conflicts. In counting them **every triangle on two parts can be ignored**, regardless of multiplicity. This holds also for a return against an actual surviving exterior, with the partition chosen after seeing it.

The proof of the conditional inequality is finite and self-contained. It uses the colour sampling idea of [RainbowExpansion](RainbowExpansion.md) and a direct local counting argument. It needs neither the hypotheses on nominations there nor an external independence estimate. We give an explicit, if small, constant. At Ramsey order one can force $\Omega(C/\log^2 C)$ rainbow triangles per edge in the triangle alternative, spread across $\Omega(\sqrt C/\log^2 C)$ different members of the near-maximum family.

## 1. The conditional test

In a four-clique-free $G$ freeze the forbidden cliques, namely bare edges and triangles. For any safe $T$ take $P$ of $m$ outside points, each individually safe with $T$. This includes $T=\varnothing$ and all vertices. Partition $P$ into parts each properly colourable in $q$ colours in the original graph. Call an edge crossing if its ends lie in different parts and a triangle rainbow if its vertices lie in three different parts.

Take **any** set $E$ of crossing host edges containing the crossing bare edges and the crossing edges having a common neighbour in $T$. Let $L$ count rainbow triangles in $P$ not containing an edge of $E$. Write $e=|E|$. A triangle can thus be paid for at any of its edges, jointly with other triangles.

Suppose no more than $d\ge1$ points of $P$ can simultaneously accompany $T$. For every $0<\rho\le 1/q$ with $z=\log_2(\rho m/(32d))\ge2$,
$$
       \boxed{\quad e+\rho L\ \ge\ \frac{m^2}{256d}
                     \frac{z-1}{\log_2(2+4z^2)}.\quad}                  \tag{1}
$$
There is also a test at every scale, with no lower requirement on $z$:
$$
       d\ge \rho m-\rho^2 e-\rho^3 L .
$$
**Repeated tips.** Both tests remain valid with the following smaller value of $L$. Fix the proper colourings, and assign every uncovered rainbow triangle to any one of its edges. For each assigned edge count the distinct pairs (third part, colour of its tip) occurring among triangles assigned to that edge. Sum over assigned edges. Even if all colour names are forgotten this costs at most $q$ per distinct third part per edge.

At zero allowance $P$ must be empty. With $\rho=1/q$, one may also use (1) with $L=0$ by projecting every remaining rainbow triangle onto any one of its edges and adding these edges to $E$.

**Smaller-cap use.** At a least failing cap $C$ with $N=|G|>M(C)$, delete $D$ with $|D|<N-M(C-j)$, $1\le j\le C$. Here $M(r)$ is the maximum triangle-free order at independence at most $r$. There must be an intrinsic survivor $T$ in $G-D$ of size at least $C-j+1$. In (1) choose $P$ from the individually available points of $D$ and $d=C-|T|$. All tests must hold on that one $T$. If every such candidate admits a violation, the induced remainder has cap at most $C-j$ and its order exceeds the smaller Ramsey price. In a general host, violating (1) for every frozen-safe exterior at a fixed $d$ instead supplies an [adaptive option](AdaptiveQuotas.md) of size $d+1$ from $D$. The first use permits recomputing supports on the exterior, the second needs the frozen hypothesis.

## 2. Proof

Choose independently in each part one uniform colour, allowing empty classes, and keep that whole colour class with probability $\rho q$, independently across parts. Each point survives with probability $\rho$, and survival events across different parts are independent. The sample contains no internal edge. Keep the surviving edges of $E$ and add one edge per surviving uncovered rainbow triangle. In the resulting graph every independent set can join $T$. No single point is blocked, all mandatory pairs are accounted for, and **every nonrainbow triangle has disappeared**. The graph remains four-clique-free. For the repeated-tip test, whenever both ends of an assigned edge survive, add the edge once if any of its assigned triangles survives. The chance for one particular third part and tip colour to supply a surviving tip is at most $\rho q/q=\rho$, since that colour must be chosen and the part must be active. The two endpoints lie in different other parts, so the expected extra cost is at most $\rho^3$ per recorded pair. Deleting one endpoint of each sampled edge and averaging gives the all-scale test.

For the sample order $n$ and graph size $a$ we have $\mathbb E n=\rho m$, $\mathbb E a\le\rho^2 e+\rho^3 L$. Some nonempty outcome has
$$
          n\ge\rho m/2,\qquad a/n\le 2\rho(e+\rho L)/m.
$$
Indeed outcomes meeting the first bound contribute at least half the expected order, so use their order-weighted mean. Keep the vertices of degree at most $4a/n$, leaving $n'\ge n/2$ and maximum degree $D_0\le4a/n$.

Draw a uniform independent set on this last graph. Choose a uniform vertex and expose the independent set outside its closed neighbourhood. Write $p$ for its conditional inclusion probability and $\mu$ for the conditional expected number of selected neighbours. Since independence is at most $d$,
$$
        \mathbb E p\le d/n',\qquad \mathbb E\mu\le D_0d/n'.
$$
There is a common vertex and exposure with $p\le4d/n'$ and $\mu\le4D_0d/n'$ by Markov (a zero mean causes no problem). The available neighbours induce a triangle-free graph on $s$ points with $Z$ independent sets including the empty set. Then $p=1/(1+Z)$. Hence $Z\ge n'/(8d)$ and $w=\log_2 Z\ge z$.

The available graph has independence at least $\sqrt{s}/2$: either use a neighbourhood of size at least $\sqrt{s}$ or greedily select at least $s/(\sqrt{s}+1)$ points. All subsets of an independent set count, so $s\le4w^2$. At least half the $1+Z$ configurations select at most $2\mu$ neighbours. Since $\mu\ge(Z-1)/(Z+1)>1/2$, these configurations can be encoded by $\lfloor2\mu\rfloor$ symbols from $s+2$ choices: pad a sorted list with zeros, and reserve an extra symbol for the centre-only configuration. Thus
$$
       \frac{z-1}{\log_2(2+4z^2)}
       \le\frac{w-1}{\log_2(2+4w^2)}
       \le 2\mu\le 8D_0d/n'\le 256d(e+\rho L)/m^2.
$$
The first function increases for arguments at least two since the natural log of its denominator's argument exceeds two and $(w-1)8w/(2+4w^2)<2$. This proves (1).

## 3. A robust core on the same near-maxima

Let $N>M(C)$ at a least failure. Every open neighbourhood is safe, so $\Delta(G)\le C$. Deleting a closed neighbourhood lets us return its centre, giving $N\le M(C-1)+C+1$. Thus $N=\Theta(C^2/\log C)$ by [Ramsey growth](RankLoss.md).

Take any fixed positive-density region of the original graph and **any** partition there with $q\le C^{1-\epsilon}$ colours per part, for fixed $\epsilon>0$. Put $m$ equal to its order. Use either row below with $0<\delta<\epsilon$ fixed and $K$ a sufficiently large constant depending on the density and the Ramsey lower bound.
$$
\begin{array}{c|cc}
 \rho & u & v\\ \hline
 K\log C/C & C/\log C & C/\log^2 C\\
 C^{-1+\delta} & C/\log\log C & C^{1-\delta}/\log\log C
\end{array}
$$
Here and below unmarked logs are natural. Apply (1) with $T=\varnothing$ and $d=C$. In the first row $z\ge2$ by the choice of $K$, in the second $z=\Theta(\log C)$. In either row $\rho\le1/q$ eventually. Thus there is a constant $\gamma>0$ such that every set of crossing edges containing the crossing bare edges satisfies
$$
                      e+\rho L\ge \gamma m u.                         \tag{2}
$$
In particular, after an arbitrary deletion of at most $\beta m u$ crossing edges, for a sufficiently small fixed $\beta>0$, the remaining crossing graph contains one of the following subgraphs with at least $\beta m u$ edges and minimum degree at least $\beta u$ on its vertices.

* Every edge is originally bare.
* Every edge has tips of at least $\beta v$ distinct (third part, colour) pairs in rainbow triangles **in the subgraph**, so at least $\beta v/q$ different third parts.

Start $E$ with the deleted edges. If at least $2\beta m u$ bare edges remain, prune low-degree vertices to obtain the first outcome. Otherwise add all those bare edges to $E$. On the remaining crossing graph repeatedly remove a vertex of degree less than $\beta u$ or an edge with fewer than $\beta v$ remaining rainbow tip pairs (third part, colour). Put the edges lost at vertex removals into $E$ at cost at most $\beta m u$. If fewer than $\beta m u$ edges survive, put these into $E$ too. Then $e\le5\beta m u$. Assign each rainbow triangle not hit by $E$ to the first of its edges removed, necessarily at a low-multiplicity removal. Use the repeated-tip count throughout. Thus $L\le m C\beta v/2$, and $\rho C v\le\max(K,1)u$, contradicting (2) for sufficiently small $\beta$. The two rows may produce different subgraphs. They assert nothing about their intrinsic safe ranks.

For the application choose $j=\lfloor\theta C\rfloor$ for fixed $0<\theta<1$. The [disjoint construction](ActiveTipPrices.md#a-simultaneous-application-without-a-supplied-region) starts at any prescribed maximum and yields $\Omega(C/\log C)$ disjoint safe sets of size at least $C-j+1$, since $N-M(C-j)>M(j)$. Their union has positive density. Use these very sets as parts. Each is triangle-free and needs at most $2\lceil\sqrt C\rceil+1$ colours. Repeatedly remove a neighbourhood of size at least $\sqrt C$ as one class until greedy colouring finishes. The core theorem therefore applies. In the triangle outcome of the first row, **every surviving edge is supported in $\Omega(\sqrt C/\log^2 C)$ different other near-maxima**. If one of its ends belongs to the earliest set in the deletion order, all of these supports lie later. In particular even satisfying all tests between pairs by two-part triangles would leave the entire bill (2) to be paid by bare edges and three-part triangles. The same conclusion holds for any positive-density subunion.

## 4. An order-matched pair control

Let $C$ be even, use $N=M(C)+1$ positions, and partition into full parts of size $C$ with at most one partial part. Split each full part into two halves indexed cyclically modulo $C/2$. Between each pair of parts put $r=\lfloor\sqrt{\log C}\rfloor$ disjoint perfect matchings from the first half of each to the second half of the other, using offsets $0$ through $r-1$. Restrict a final full part to obtain the partial part. There are no other edges.

The graph is bipartite, all edges are bare, and its maximum degree is $O(C/\sqrt{\log C})$ by Ramsey growth. Every full pair has safe cap exactly $C$ by a perfect matching. A pair involving the partial part has cap at most $C$ by restriction. Thus every test implied by the cap on an individual pair passes simultaneously, including tests in both directions and on subsets. The full parts remain intrinsically safe under all deletions outside them.

Nevertheless $L=0$ and all crossing edges together have size $O(N^2 r/C)=o(N C/\log\log C)$, violating the second row of (2). In fact either global side contains a safe set larger than $C$ for large $C$. This control has the target order and fails the original cap. It demonstrates the information lost in restricting comparisons to pairs.

The surviving alternatives are a dense crossing bare graph or a supply of repeatedly supported crossing edges using genuinely different parts. Converting either core into an affordable common deletion remains open. [Checks](rainbow_returns.py) exercise the sampling and conditioning bounds, the conditional return implication and the pair control.
