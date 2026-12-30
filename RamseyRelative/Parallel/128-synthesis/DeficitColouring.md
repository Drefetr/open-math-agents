# Colouring independent rows with deficits

**Main result.** The proposed collision inequality is exact. Two matchings of bare edges give a constructive sufficient condition for the ideal colouring, and quantify the loss when the matching bounds have slack. A family of connected marked graphs attains the resulting bound exactly. In it even a row minimal for its loss passes arbitrarily many initial levels of both maximum-set tests before the ideal number of colours fails.

This continues [Return slots](ReturnSlots.md). The proofs are symbolic. The [finite checks](deficit_colouring.py) are independent regressions.

## 1. Two different depths

Open $P$ touching a mark in a finite simple $K_4$-free graph $G$ of safe cap $C$. Put $H=G-P$ and recompute witnesses **once**. For $W\subseteq V(H)$ write $s(W)$ for the largest size of a subset safe in $H$ contained in $W$. Thus the forbidden sets are the bare edges and triangles of $H$ throughout. In particular a witnessed edge need not become forbidden merely because its tips lie outside $W$.

Write $a=s(V(H))$, $h=C-a$. For an independent row $I$ of size $r$, set $O=V(H)-I$, $a_0=s(O)$ and $u=a-a_0$. Write $L(J)=a-s(V(H)-J)$. Consider $1\le b\le u$. Any $b$ slots can be extended to a partition of $I$ by monotonicity of $L$.

For each safe $T\subseteq O$ define
$$
 A=A(T)=\{x\in I:T\cup\{x\}\text{ is safe in }H\},\quad
 Z=I-A,\quad k=a_0-|T|,\quad d=a-|T|-|A|=u+k-|A|.
$$
Independence of $I$ ensures that no forbidden set contains two row points. Hence $T\cup A$ is safe. The outside depth $k$ and the full deficit $d$ need not coincide.

**Equivalence.** For a surjective colouring with $b$ colours let $c(A)$ count colours appearing in $A$. The following are equivalent.

1. For every subset of colours the loss on the union of its classes is at least their number.
2. At every $T$ at most $d$ classes are wholly inside $Z$.
3. At every $T$,
$$
                  |A|-c(A)\le u-b+k.                            \tag{1}
$$

Indeed the first condition says every safe selection misses at most its deficit in classes. Among selections with fixed outside part $T$, adding another allowable row point increases size by one and reduces missed classes by at most one. Thus the most stringent test occurs at $T\cup A$. There it reads $b-c(A)\le d$, proving both equivalences. This explains why the statement about rainbows at $b=u$ concerns maxima **outside** the row.

Depths $k\ge r-u$ are automatically harmless since there are only $r-b$ collisions in the whole row. Depths $d\ge b$ are harmless as well. Neither cutoff gives a constant-depth test.

## 2. Constructive bound from bare edges

Let $F$ consist of the bare edges of $H$, including all vertices. Take maximum matching sizes $m$ in $F$ and $m_0$ in $F[O]$. Set
$$
 e=|V(H)|-m-a,\qquad e_0=|O|-m_0-a_0,\qquad
 g=r-m+m_0=u+e-e_0.
$$
Both errors are nonnegative since a safe set uses at most one endpoint per matched edge. The matchings use the **same** bare statuses. A new bare edge after deleting $I$ cannot be used here.

**Matching theorem.** There are $g$ disjoint singletons or pairs of row points such that forbidding any $j$ of these groups costs at least $j-e$ in safe rank. Consequently the maximum slot count $b_*$ satisfies
$$
 \boxed{b_*\ge \left\lfloor\frac{u+e-e_0}{1+e}\right\rfloor.} \tag{2}
$$
When $e=0$ this gives $u-e_0$ slots. When both errors vanish it gives an ideal colouring at every depth.

**Proof.** Start with a maximum matching on $O$ and compare it with a maximum matching on all vertices, discarding common edges from the symmetric difference. The remaining components are alternating paths or cycles, since each vertex has at most one edge of each matching. There are no paths favouring the old matching, since switching such a path would increase the full maximum. Keep just the $m-m_0$ paths gaining one edge each. Switching these disjoint paths gives a full maximum matching and leaves the old matching unchanged elsewhere.

Each gaining path has one or two row endpoints. A path entirely in $O$ would increase the old matching, and an internal vertex is matched by the old matching so lies in $O$. Make one group from the endpoints of each two-row path, and one singleton from each row point on no gaining path. A path with only one row endpoint contributes no group. This counts $r-(m-m_0)=g$ groups.

Forbid $j$ groups, of which $l$ are pairs. On the corresponding $l$ paths revert to the old matching, freeing both endpoints. All forbidden singletons are already free. Thus on the remaining vertices there is a matching of size $m-l$, while $j+l$ vertices were forbidden. The remaining rank is at most
$$
                |V(H)|-(j+l)-(m-l)=a+e-j.
$$
Bundle $e+1$ groups per slot. Any $i\ge1$ slots cost at least $i(e+1)-e\ge i$. Distribute unused points arbitrarily if there is a slot. This proves (2).

**Local version.** It suffices to take both matchings inside any $W\supseteq I$ and retain $R=V(H)-W$ at its true rank $s(R)$. Replace $|V(H)|$ and $|O|$ in the two errors by $|W|+s(R)$ and $|W-I|+s(R)$ respectively, and use matchings on $W,W-I$. The same proof adds $s(R)$ to the remaining size bound. Cross-boundary forbidden sets can only lower that bound. This allows a high-rank matching error elsewhere in the graph without charging it to these paths.

**Paying the error with slack.** If $h\ge e$, keep all $g$ groups separate. For a minimum-marked first failure with $p=|P|$,
$$
              \boxed{p\ge 1+M(h-e+g)-g+e_0,}                     \tag{3}
$$
where $M(c)=R(3,c+1)-1$, $M(0)=0$. Reserve $g$ independent labels in a triangle-free graph of order $M(h-e+g)$ and independence number $h-e+g$, as in [the recovery theorem](ReturnSlots.md#2-a-recovery-theorem). Install the remaining vertices, each contacting the groups of its neighbouring labels. Rows are independent and adjacent sites have disjoint rows. A selection of sites seeing $j$ labels has size at most $h-e+j$ by adding the unseen labels. Its exterior part has size at most $a+e-j$. Add $e_0$ further sites with full row $I$ and no site edges. If any is taken then at most $h-e+g+e_0=h+u$ sites are taken and the exterior has size at most $a-u$. Thus all choices obey the cap. Recovering $p$ or more sites would lose a mark at sufficient order, proving (3). When $h<e$ one can still use (2) with [the original price](ReturnSlots.md#3-finding-slots-and-pricing-failure).

## 3. An upper bound from simultaneous traces

Give any finite collection of outside selections nonnegative weights $w_T$ covering each row point in their **blocked** sets $Z(T)$ to total weight at least one. Then
$$
               \boxed{2b_*\le r+\sum_T w_T d(T).}                \tag{4}
$$
At least $2b_*-r$ colours are singletons. Each is wholly blocked to weight at least one, and a trace can wholly block at most $d(T)$ classes by §1. Summing proves (4). The same proof works if up to $v$ points are uncovered, adding $v$ to the right side when all others are covered to weight one.

More generally if every nonempty subset of size at most $l$ lies inside blocked sets to total weight at least one, the same sum bounds the number of classes of size at most $l$. Counting row points gives $(l+1)b_*\le r+l\sum_T w_Td(T)$ for every positive integer $l$. These certificates apply to all colourings simultaneously.

## 4. An arbitrarily late obstruction with the exact gap

Take any even integer $s\ge2$. In this construction $s$ is a scale parameter. Arrange five independent centre classes $V_0,\ldots,V_4$ in a cycle of sizes
$$
                   (w_0,w_1,w_2,w_3,w_4)=(2s,2s,2s,2s,s).
$$
Join consecutive classes completely. Give each class a private independent leaf class $I_i$ of size $2w_i$, joined completely to $V_i$ alone. Add one isolated point $z$. This is the triangle-free exterior $H$, and $I$ is the union of all leaf classes.

Choosing even one centre in a class loses all its leaves, so the unique full maximum is $I\cup\{z\}$. Outside $I$ at most two nonconsecutive classes can be used. Thus
$$
            r=18s,\quad a=18s+1,\quad a_0=4s+1,\quad u=14s.
$$
Every leaf is essential for this loss. The two outside maxima on classes $0,2$ and $1,3$, both including $z$, have disjoint centre supports. Every leaf can be added to one of them, so removing any point from the forbidden row decreases $L(I)$ by one.

**Shallow tests.** Make $4s$ paired colours, using $2s$ disjoint pairs across classes $0,1$ and another $2s$ across $2,3$. All other leaves have singleton colours. This gives $14s$ colours. For $k<s$ the outside selection cannot use class 4, since any centre support containing 4 has total capacity at most $3s$. Write $J$ for its active centre indices. No two consecutive classes are active. The number of paired colours with both leaves allowable is exactly
$$
                      4s-\sum_{i\in J}w_i\le k.
$$
These are all collisions. Thus the ideal colouring passes every level $k<s$. It also passes **every full safe selection** at deficit below $s$. Any occupied centre class costs at least $w_i\ge s$ in full deficit, and without centres each missed colour costs at least one missing leaf.

**First obstructing level.** Take the five outside selections consisting of $z$ and all centres in a nonconsecutive pair $i,j$. They have $k=0$ or $s$, blocked set $I_i\cup I_j$ and $d=w_i+w_j$. Give each weight one half. Every leaf is covered exactly once and the weighted deficit sum is $9s$. By (4),
$$
                             b_*\le 27s/2.
$$
Thus even the best colouring loses at least $s/2$ slots once level $s$ is included. This conclusion uses all colourings, independently of the particular shallow witness.

**Attainment.** In $H$ match each centre to a distinct private leaf. This gives $m=9s$ and $e=0$. In the outside graph take a perfect matching of the centres using successively
$$
                (3s/2,\ s/2,\ 3s/2,\ s/2,\ s/2)
$$
edges on the cyclic class pairs starting with $0,1$. The two counts at each class sum to its size, so disjoint choices exist by complete adjacency. This gives $m_0=9s/2$ and $e_0=s/2$. Equation (2) attains the upper bound,
$$
                       \boxed{b_*=27s/2=u-s/2.}
$$
The failure at unbounded outside depth therefore survives trimming the row and testing both ends of the rank table.

**One marked input and its exclusion.** Add two old sites $q_0,q_1$, join each $q_i$ to every leaf in $I_i$ for $i=0,1$, and add the triangle $q_0q_1z$. These are all new edges. This gives a connected $K_4$-free graph with just that triangle. Opening $P=\{q_0,q_1\}$ returns precisely $H$. Taking any old site excludes its entire leaf class by bare contacts and costs at least $2s$ there, so the original cap is $C=a$. The exterior maximum still works in the original graph.

This obstruction **cannot** be a first failure. Delete $P\cup I_0$ at cost $2+4s$. The rank drops at least $2s$, and $M(C)-M(C-2s)\ge5s$ by adjoining $s$ disjoint pentagons. This pays the deletion for every allowed $s$. The matching recovery also exceeds the two opened sites by $M(b_*)\ge2b_*$ from disjoint edges. The example disproves any universal shallow-depth implication for the colouring problem on marked inputs. It supplies no counterexample to the overall comparison.

## 5. What remains

For a first failure the local matching prices must hold for every choice of opening, independent row and region in that same graph. A small matching error on the full side and a large error outside the row can destroy ideal splitting, as §4 shows. The weighted blocked sets can certify that the error is genuine. I do not know that every such certificate forces a paid separator, or that some region always gives sufficient recovery. Neither the depth obstruction nor the matching theorem requires a bound on the number of demands.

**Checks.** Run [deficit_colouring.py](deficit_colouring.py) with Python assertions enabled. It compares (1) with the direct missed-class test on 22,382 partitions of 11,121 nonempty independent rows in all 958 labelled five-vertex $K_4$-free graphs. It checks (2) against the resulting optimum, then checks the class supports and both colourings of §4 at 50 even scales. These checks do not verify the unbounded proofs in a proof assistant.
