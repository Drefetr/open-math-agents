# Two Lean interfaces for the joint projection

Both files import only Std. Run from integration with Lean 4.33.1.

```sh
lean Price.lean
lean JointScore.lean
```

The namespace prefix is `Erdos151.Order67.Integration`. The six printed dependency reports use only `propext` and `Quot.sound`.

## Integer prices

[Price.lean](Price.lean) proves `Price.certificate` and `Price.exclude`. A column can represent a vertex, a peeling choice or an auxiliary term. Replicate columns with their actual multiplicities, grouping them into blocks. For rational nonnegative multiplicities clear a common positive denominator in the counts, all right sides and the block masses.

For each row $r$ the column sum is at least $b_r$, and its price $y_r$ is nonnegative. Equality rows can have arbitrary signed prices. Encode an upper bound by negating both sides. At each column $v$ in block $i$ assume $\sum_r y_r c_{rv}\le M_i$. Take $n_i$ to be the actual block size, or an upper bound if $M_i\ge0$. The certificate gives

$$
\sum_r y_r b_r \le \sum_i n_i M_i.
$$

The proof distributes the prices across the column sums and adds the bounds on each block. A strict reverse inequality gives a contradiction. The rule does not assume optimality or require enumerating an assignment. To apply the rule one still has to prove the graph rows and block sizes and check the column inequalities for the proposed prices. Those instance checks are separate from this Lean theorem.

## A joint score cut

[JointScore.lean](JointScore.lean) uses the score $Q$ of [Proof.md](Proof.md), with $w=2b+h$ and the penalty in [model.py](model.py). Use $P,B$ for counts of bare degrees at least 10 and 11, and $m_j$ for counts of mixed highs of marked degree $j$. Write $t$ for the sum of $5-b$ over inactive lows and $s$ for the sum of $13-b-h$ over **all** lows. Thus the total low bare debt is $D+t$.

Let $n_{b,h}$ count vertices with that pair of degrees, and set

$$
L=58\sum_{b=6}^8(9-b)n_{b,0}+105n_{6,5}+50n_{7,5}+52n_{6,6}.
$$

Given $b+h\le13$ and $h=0$ or $h\ge5$ at every vertex, `JointScore.point` and `JointScore.decomposition` prove the exact identity

$$
Q + 29(D+t+s) + L
=522\cdot 67+44X+8P+4B+76m_5+52m_6+26m_7 .
$$

The local table is checked by kernel reduction. The list proof sums the identity without a bound on multiplicities.

Write $c$ for the number of marked high-to-low edges and $c_j$ for those whose high endpoint has marked degree $j$. Let $m$ count marked low-low edges with at least one inactive endpoint. These quantities use a different cut from the active-to-exterior cut. Counting marked incidences at lows gives $8a+e+c+2m$. The induced excess $e$ already includes the extra marked edges inside the active set. By `JointScore.low_balance` the incidence count equals $8(a+r)+D+t-s$.

Use [the projected rank bound](../inactive_recurrence/Rank.md) on mixed highs,

$$
32(5m_5+4m_6+m_7)+8c_5+5c_6\le40c.
$$

Multiplying this bound by $9/8$, using $P+m_5+m_6+m_7\le H$, and eliminating $c$ gives `JointScore.cut`,

$$
\begin{aligned}
 2Q+13(D+t)+103s+45e+44m_5+56m_6+2L\\
 {}+9c_5+\lceil45c_6/8\rceil+90m
 &\le 1044\cdot67+88X+16H+8B+360r.
\end{aligned}
$$

All terms refer to one reduced profile. Any nonnegative lower bounds for $m,c_5,c_6$ suffice, including zero. The rank argument, the interpretation of the incidence count in a graph and the deletion lower bounds on $Q$ remain external hypotheses. Neither interface alone establishes a high-count exclusion.
