# Exclusion of active order 24 at 33 original highs

Assume the hypotheses and inherited inputs of [Triple](../upper/Triple.md).
Write $A$ for the active set, $H=33$ for the original high count,
$J$ for the induced marked graph on $A$, and $a=|A|$.
Here $a=24$, $e=2|E(J)|-8a$, $D=\sum_A(5-b)$ and $q=D-e$.
Use only the completion between existing highs of the previous proofs.
It preserves $A,J,D,H$. No signing is used.

**Theorem.** All 26 entries at $a=24$ in [Open33.csv](../Open33.csv) are impossible.
Consequently the original noncolourable 33-high branch requires $a\ge25$.

## Common inputs

By [Frontier](../../critical_transfer/Frontier.md) and the minimum order
of 24, each minimal witness spans $A$, has maximum degree ten and has
106, 107 or 108 edges. Deleting any active vertex therefore permits a good
colouring. The ambient graph induced on $A$ has maximum degree ten by
[Boundary24](../../inactive_recurrence/Boundary24.md).

In the existing vertex columns write $r,a_v$ for bare and marked
neighbours in $A$, $t$ for high bare neighbours, $h=d-b$ and $k$ for
the independence number of the completed marked link. Thus $r+a_v\le10$
at active vertices. There are only ten inactive lows, so $b-t-r$ is
at most ten minus the inactive indicator. In the summed high-root row of
[Upper40](../upper/Upper40.md), one neighbour in $A$ already forces
a colourable remainder. The floor for this case is $4T_{12}(66-d)$.

For a pure thirteen use [AnchorDemand](../../pure_neighbourhoods/AnchorDemand.md).
At $l=13-t$ low neighbours, require $l\le4$ and raw demand at least
$198+2\gamma_l$, with $\gamma=(0,0,1,3,3)$. In Width24 and Weight24 add
$2\sum(5-b_y)$ over its low neighbours at $l=4$ and $\sum(5-b_y)$
at $l\le2$, as allowed by the repeated low-contact estimate there.

## Small debt, $0\le q\le7$

Keep both the legacy weighted comparison and the exterior triple
of Triple. First observe that the number of active vertices with
$a_v=10$ is at most 7, 10 or 12 according as $e=20,22,24$.
Indeed a witness with 106, 107 or 108 edges has at most 7, 10 or 9 tens
by Frontier. Each extra edge in $J$ can produce at most two more.

Width24 maximises $100W$ with target 136000, where $W=\sum(d+b)$.
The certified strict upper bound implies $W\le1358$ by parity.
For the next calculation even $W\le1360$ suffices.

For a high root $x$, delete its closed neighbourhood. With inherited
labels the width lost is
$$
 2\sum_{y\in N(x)}(d_y+b_y)-2|E(N(x))|.
$$
All edges within the neighbourhood are marked. Their doubled count
is at most $c_x=\min(2\lfloor h^2/4\rfloor,hk)$ by Mantel and the
link completion. The remaining width is at least
$$
 P_x=\begin{cases}
 4T_{12}(66-d),& r+a_v>0,\\
 \min(4T_{12}(66-d),20+4T_{12}(65-d)),& r+a_v=0.
 \end{cases}
$$
Indeed in the second case all of $A$ remains. Deleting a witness ten
costs at least twenty more width units from its surviving internal
spokes and leaves a colourable graph. In either case both comparisons
have independence number at most twelve since an independent set is
safe and can be enlarged by $x$. These comparisons can differ between
roots and from the triple and legacy comparisons.

Now group the high roots by the existing group $p=(b,t,f,[h=0])$,
where $f$ indicates membership in $A$. Put $U_y=2b_y$ at pure
vertices and $U_y=13+b_y$ otherwise. Let $m_p$ be twice the sum
of $U_y-d_y-b_y$ over incidences from roots of group $p$ to neighbours
$y$. Each $m_p$ is nonnegative. We have
$$
 \sum_{x\in p}(1360+c_x-P_x)-2\sum_{x\in p}\sum_{y\in N(x)}U_y+m_p\ge0,
 \qquad
 \sum_p m_p\le 2\sum_{h_y>0}(13-d_y)(t_y+h_y-a_y).
$$
The second bound holds because all highs are outside $A$.
The rows are called root and slackH. The new column family mix has
total mass at most $67\cdot13^2$ since $2d(13-d)\le13^2$.
The ability to price these groups separately gives the Roots24 contradiction.

## Large debt, $q\ge8$

Only $(e,D)=(22,30),(22,31)$ remain. Use the weighted comparison and
the pair of extra rows below, without any crossing extension.
The sum of $2b+a_v$ over $A$ is $18a-2D+e>16a$.
Some $x$ has $2b_x+a_x\ge17$. Since $a_x\ge8$ and $b_x+h_x\le13$,
it has $(b_x,h_x,a_x)=(5,8,8)$ or $(4,9,9)$.

Use $F$ and $g$ from [Order67Excess16, Section 3](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Excess16.md).
The increase in the paired degree floor sum when deleting $x$ is at
least $8\cdot58+5\cdot76-F(18)=760$ or
$9\cdot58+4\cdot76-F(17)=684$, respectively. All marked neighbours
are active in both cases. The omission proof there applies unchanged,
since no high loses a marked spoke by the deletion. With $w=d+b$,
$c_y=58+\min(58,g(w_y))$ at highs of marked degree two or three,
zero elsewhere, and $M_{HH}$ the number of marked edges between highs,
the necessary rows are
$$
 -\sum F(w_y)\ge684,\qquad
 -\sum (F(w_y)+c_y)+126M_{HH}\ge684 .
$$
These are weak and bonus. Weight24 gives the contradiction.

## Replay

Run `python3 -B Order24.py` with g++ and assertions enabled.
It regenerates the common columns and uses the integer checker
[Residual.py](../upper/Residual.py) with one distinguished cut
and family rounding allowances. Each certificate covers every relevant
cut in its stated range.

| Certificate | Cuts | Largest corrected numerator at scale $10^8$ |
|---|---:|---:|
| Width24 | 24 | −8,619,908,171 |
| Roots24 | 24 | −21,589,574,892 |
| Weight24 | 2 | −35,762,559,523,740 |

The proof does not apply to the separate colourable branch.
