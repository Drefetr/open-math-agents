# A common Ramsey price for paths of lengths two to four

The centres can be **any independent set**. We allow all pairs
at distance three and charge shared neighbours only once. The
price is a packing with separate limits on internal vertex use.
When too few short paths are available the proof builds one
smaller-cap graph. In the four-step case the two points next
to the centres come from actual blockers in a common selection.

## 1. Statement

Take one four-clique-free graph $G$ of maximum order $n=L(C)$
at a least failure $L(C)>M(C)$, where $M$ denotes triangle-free
Ramsey order. Safety excludes triangles and edges without tips.
Take any preliminary deletion $Y$ and any independent set $A$
outside it of size $r\ge1$. Fix
$$
 64\le s\le r,\quad d=r-s+1,\quad
 B=n-M(C-d)-|Y|-r,\quad 1\le t\le\sqrt{s}/8,\quad b=\lfloor s/16\rfloor
$$
with integer $s,t$. Use an integer $h\ge1$ and put
$$
 D=\max\left\{1,\sqrt{3\sqrt{rCt}+Ct/h},\quad
         3\sqrt{2Ct/s}+2Ct/(sh)+ht\right\}.
$$
Assume $s>8192D\log(4C)$, with natural logs.

**Theorem.** In $G-Y$ there are paths between distinct centres,
internally outside $A$, with counts $m_j$ by length, such that
$$
            \boxed{ m_2+2m_3/t+3m_4/b\ \ge\ B. }                 \tag{1}
$$

* Use one two-step path per point seeing at least two centres.
  Those middle points occur nowhere else.
* The three-step paths have distinct middle edges between
  different private links. Their internal degrees of use are
  at most $t$.
* The four-step paths have distinct unordered pairs of points
  next to their centres, in different private links. Their
  middle points see no centre. Each internal vertex occurs
  in at most $b$ of these paths. A private link consists of
  points seeing exactly its own centre among $A$.

Centre use is unrestricted. On the four-step paths the internal
vertices may include tips and endpoints from different selections.
Section 3 specifies the stronger joint property at each step.
The bound also holds with $B$ replaced by $M(d)-|Y|-r$ in
any graph of maximum order at cap $C$, by disjoint Ramsey
recovery. Only the displayed sharper price uses first failure.

The displayed packing contains at least $B/10$ paths with
disjoint interiors. Keep the two-step paths. Greedily take
three-step paths until maximal, say $u$ paths. Their interiors
account for all $m_3$ paths of that type, so $m_3\le2tu$.
They meet at most $2bu$ four-step paths. Greedily take $v$
of the remaining four-step paths until maximal. Then
$m_4\le2bu+3bv$, giving $B\le m_2+10u+9v$.

If only disjoint interiors are wanted, a separate run gives
at least $B/3$ paths. Repeatedly remove all internal points
of any short path. Until the bill reaches $B$ such a path
exists: use a shared neighbour first, then a cross edge,
and in their absence apply §3. This simpler count does not
give the multiplicities in (1).

## 2. The palette calculation at distance three

First remove the shared neighbours and allow arbitrary further
deletions off the centres. Denote the remaining private links
by $L_i$, their union by $U$, and the graph after also deleting
the centres by $H$. Suppose the graph of edges between different
links has maximum degree below $t$. Colour just those edges'
underlying graph on $U$ greedily with $t$ colours. Each colour
class is originally safe: inside links the old centres supply
the tips, and across links there are no edges within a class.
Hence $|U|\le Ct$.

Within each link of size $l_i$ take a proper colouring with at
most $3\sqrt{l_i}$ colours as in [PaletteRecovery §3](PaletteRecovery.md).
Split each class into parts of size at most $h$. With $k_i$
parts and $N$ parts overall,
$$
 k_i\le3\sqrt{l_i}+l_i/h,\qquad N\le3\sqrt{rCt}+Ct/h.
$$
Use only links of size at most $2Ct/s$ for additions.
Fewer than $s/2$ links are omitted. Each used part sees
at most $D$ other used parts by old edges, counting at most
$k_i$ within the link and $h(t-1)$ outside it.

Take cells between used parts of different links. A chosen
cell inserts all **missing** contacts with no common neighbour
in $H$. There is one simultaneous choice keeping these additions
bare such that in every safe selection of the output, any $m$
selected points from distinct used links span fewer than
$$
                      256(m+1)D\log(4C)                           \tag{2}
$$
eligible missing contacts.

Here are the changes to the [local lemma proof](PaletteRecovery.md#2-proof-of-the-construction).
Choose cells independently at rate $p=1/(32D)$. Forbid two
chosen cells sharing a part when their opposite parts have
**any** old edge between them. A cell has at most $2D$ such
partners. Forbid triangles on parts as before. These tests
exclude all triangles using additions, since the opposite
ends of two additions in one cell are independent. For each
tuple violating (2) forbid missing all its eligible cells.
Distinct links ensure these cells are distinct.

With twice their probabilities as weights, collisions and
triangles contribute at most $4Dp^2+2Np^3$ at a cell.
Give a tuple with $f$ eligible cells weight $\exp(-pf/2)$.
There are at most $(Ct)^m$ tuples of size $m$. For the
probability calculation one may replace $D$ by
$D'=\min(D,C^2)$ in $p$: there are at most $Ct\le C^2$
parts and $D'$ still bounds the needed degrees and $\sqrt N$.
Tuple weights sum to at most
$\sum_{m\ge1} C^{2m}(4C)^{-4(m+1)}<1/(512C^2)\le p/16$.
Thus the total per cell is below $p/4$ (use $D'$ also in the
collision bound). The same product argument gives (2).

## 3. Which paths a failed reduction supplies

If less than $B$ further points beyond $Y,A$ have been deleted,
the output has order above $M(C-d)$. It therefore has a safe
selection of size at least $C-d+1$. It was originally safe.
At least $s$ centres are blocked, since all unblocked centres
can return together. Choose one blocker at each of $s$ such
centres, either an originally bare neighbour or an adjacent
pair in that link. Each selected pair has a surviving tip
in $H$ since the new contacts are bare.

Keep the $m\ge s/2$ centres among them on used links. Choose
**any** one endpoint per blocker. Fewer than $m^2/8$ pairs
are eligible by (2) and the hypothesis on $s$. An old adjacent
pair has a common neighbour in $H$ by output safety. Thus at
least $m^2/4$ pairs have a common neighbour there.

At most $m(t-1)$ pairs have a middle point in one of their
own two links: one endpoint must have a cross edge into the
other's link. At most $m(t-1)^2/2$ pairs have one in a third
link, by counting two successive cross edges from the chosen
points. Together these bounds cost at most $mt^2\le m^2/32$.
In particular more than $m^2/8$ pairs have a middle point
outside **all** links. This conclusion holds for every choice
of endpoints in these same blockers.

## 4. Paying for the packing

Delete the $m_2$ shared neighbours. Take a maximal set of
distinct cross edges with degrees at most $t$, recording the
corresponding three-step paths. Delete the vertices saturated
at $t$, costing at most $2m_3/t$. Every cross edge left was
recorded by maximality, so residual cross degree is below $t$.

Start with no four-step paths. Whenever an internal point
reaches $b$ uses on these paths, delete it. While the total
further deletion is below $B$, apply §3 anew. Among the $m$
points chosen there at most $mb/2\le m^2/16$ unordered pairs
were used on earlier four-step paths, since saturated points
are gone. Thus append a path on a fresh pair with a surviving
middle point outside all links. The middle point was originally
outside all links too, since the centres have never changed.
The path count increases and the available pairs are finite.
The process must reach the bill $B$, with at most $3m_4/b$
deletions in this stage. This proves (1). In an arbitrary
maximum-order graph use the weaker bill in §1: if the output
has cap at most $C-d$, appending a disjoint Ramsey extremizer
of cap $d$ beats maximum order below that bill.

## 5. Scales and limitation

For fixed $t$, $s$ a fixed positive fraction of $r$, and
$r^3/(C\log^4(4C))\to\infty$, take $h=\lceil C^{1/3}\rceil$.
Then $D\log(4C)=o(s)$. The same conclusion holds even for
$t=\lfloor\sqrt s/8\rfloor$ when $r\ge cC/\log(4C)$ for fixed
$c>0$, by taking $h=\lceil(C/t)^{1/3}\rceil$ in the formula.
Independent pools of this latter scale exist by the degree
bound $C$ and the Ramsey growth used in [PoolRounds §2](PoolRounds.md).
There is no assertion that such pools avoid shared neighbours.

The test gives a smaller-cap graph if the joint path price fails.
It remains possible that many shared neighbours pay it by
themselves. A large path packing is a necessary condition and
does not itself give a universal reduction.

[Checks](short_path_price.py) exercise the collision test,
actual shared tips and the two capacity constraints.
