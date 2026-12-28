# An exchange that pays for all three ranks

Let $J$ be triangle-free with $\alpha(J)\le b$, where $b=C-1\ge3$.
Use the [seven-site graph](../Private/Seven.md) with original or
reassigned anchors $A,A'$. They are independent, each hits every
top (independent $b$-set), and together they hit every near set
(independent $(b-1)$-set). Put $Z=P-(A\cup A')$.

Here is a way to avoid searching the lower list. It uses a subset
of one part of an outside bipartite transversal. The key comparison
is a rank inequality inside its neighbourhood.

## 1. A sufficient condition with no lower list

Choose disjoint independent $Y,V\subseteq Z$ whose union hits every top.
Choose a nonempty
$X\subseteq Y$ and write $M=N_J(X)$, the union of open neighbourhoods.
Use two more independent sets $B,T$ with these properties.

* $V\cup T$ hits every top and $T$ avoids $Y$.
* $B$ hits every top, and $B$ avoids $X$.
* $B-M$ avoids $V\cup T$ and hits every top missing $Y$.

**Exchange theorem.** Suppose there is an independent set
$U\subseteq M-(V\cup T)$ such that
$$
                \alpha(J[M-U]) < |X|.                         \tag{1}
$$
Then set $W=X\cup(B-M)$. The seven rows
$$
                       A,\ Y,\ A',\ U,\ V,\ W,\ T
$$
give an induced extension of $J$ at cap $b+1$. In particular
an outside independent top transversal is unnecessary. Neither
$M$ nor $M-(V\cup T)$ needs to be independent.

**Proof.** $W$ is independent by definition of $M$. The displayed
hypotheses give disjoint rows across all nine site edges. For every
independent $I$ avoiding $X\cup U$ we can form
$$
           I^*=(I-M)\cup X,\qquad
           |I^*|-|I|=|X|-|I\cap M|\ge1 .
$$
Indeed the points paid for lie in the induced graph in (1).
Write $K=U\cup W$.

* A top missing $Y$ must meet $U$ by this gain. It meets $W$
  by the third hypothesis. Any top missing $K$ would also gain,
  which proves the remaining top tests.
* A near set missing $K$ gains to at least a top. The new set
  misses $B$ since the old one missed $B-M$ and $X$ avoids $B$.
  Thus $K$ hits **every** near set.
* An independent $(b-2)$-set in $Z$ missing $K$ gains to at
  least a near set still in $Z$, since $X\subseteq Z$. This is
  impossible by the joint anchor condition.

These are all tests of [Seven §1](../Private/Seven.md#1-an-exact-three-rank-test).
Only independence in the fixed exterior was used.

A local parameter for searching (1) is
$$
 d_F(X)=\min_{\substack{U\subseteq M-F\\ U\ {\rm independent}}}
                  \alpha(J[M-U]),\qquad F=V\cup T .
$$
It suffices to consider maximal independent sets of $J[M-F]$.
If $M-F$ is independent the value is simply $\alpha(J[M\cap F])$.
In general this latter quantity is only a lower bound.

## 2. What failure forces on an actual sign

Suppose $A\cap D=\{h\}$, where $D$ is the row at $c$ on a
missing pair $ac$. Use
$$
      B=A,\quad Y=D-\{h\},\quad
      V=\{j\in P:cj,hj\text{ are both opposite-colour}\}.
$$
Assume $V$ avoids $A'$ and $D\cap D'=\varnothing$. Then
$T=D'$ works in all the initial hypotheses. Indeed $V$ avoids
$A$ by K₄-freeness, is host-independent, and hits every top
missing $Y$ by the [opposite witness rule](../Shared/Completion.md).
Such a top contains $h$. For **every** $X\subseteq Y$ we have
$h\in A-M$ by independence of $D$. The same argument permits
any independent $T$ avoiding $Y\cup A$ and covering the tops
missed by $V$, and any independent $V$ outside the anchors and
disjoint from $Y$ covering the tops missed by $Y$.

Consequently in a failure, for each of these choices and every
nonempty $X\subseteq Y$,
$$
                           d_F(X)\ge |X|.                       \tag{2}
$$
For a single $q\in Y$, its neighbourhood is independent. Thus
$q$ has to see $V\cup T$. No condition on the distance two
neighbours of $h$ enters. In particular if $A\cap A'=\varnothing$
one can test $T=A'$ as well, independently of $D\cap D'$.

There is a stronger conclusion for any $X$ with $M-F$ independent.
Each $R\subseteq X$ has
$\alpha(J[N_J(R)\cap F])\ge |R|$ by (2). Hence every such $X$
must admit a matching into $F$, by Hall's theorem.
The independent-set bound for the whole union is stronger than
this ordinary matching test, as §4 demonstrates. The proof does
not require a matching with independent image.

## 3. Two disjoint rows from the same neighbourhood

There is also a local sufficient test **before** finding a bipartite
transversal. Use $B=A$ and any top transversal $T$ disjoint from $A$,
for example the original matched row $D'$. Take a nonempty independent
$X\subseteq Z-T$ with $M=N_J(X)$ disjoint from $A$. If disjoint
independent $U,V\subseteq M$ satisfy
$$
 U\cap T=V\cap A'=\varnothing,\qquad
 \max\{\alpha(J[M-U]),\alpha(J[M-V])\}< |X|,
$$
the extension works with $Y=X$, $W=X\cup A$. Indeed the second
rank inequality shows that $Y\cup V$ hits the tops by the very
same exchange. The first inequality now proves §1, with the
other hypotheses immediate.

**Count version.** Let $M$ be independent, $s=|M|$ and
$k=\max(0,s-|X|+1)$. The two rows exist precisely when
$$
 \begin{aligned}
  \min\{|M-T|,|M-A'|\}&\ge k,\\
  |M-(T\cap A')|&\ge 2k .
 \end{aligned}
$$
Each row must have at least $k$ elements. Take $k$ copies of
each of the two allowed lists and apply Hall's theorem, or use
the points exclusive to each list first. Thus there is no trace
enumeration once the original rows are supplied. In the special
case $M$ avoids $T\cup A'$, the test reduces to $s\le2|X|-2$.
In particular a failing sign must satisfy $s\ge2|X|-1$ for every
such $X$. Equal open neighbourhoods are one way to get an
independent union $M$ in a triangle-free graph.

### A connected signed application with all four outside regions blocked

Use [Example](Example.md) with $F=K_2$, bag size $t\ge2$ and
$m\ge5$. Call the bags $X,M$. To make the signed exteriors connected,
add a single exterior vertex $z_0$ joined to the two points of
$P_0$ and every vertex of $M$, with no other contacts. These edges
are bare since their other ends are independent even in the host.

The cap is unchanged. In the sole neutral shore case, selecting
$z_0$ costs the missing index 0. Charge $a_0,a_1$ to indices 2
and 1 instead, leaving the same bound after paying for $z_0$.
With both or neither neutral shores the bound $66+t$ on the old
exterior still leaves room for this point and all six boundary
vertices. The old tops and lower witnesses persist. The two tops
projecting exactly onto the two bags force every outside hitting
set to meet both bags, ruling out independent ones on both signs
and both shores.

Now $N_J(X)=M$ has size $t$, and both bags avoid every original
link row. Use two distinct points of $M$, one each for $U,V$.
The count test with $k=1$ gives a repair on **all four** choices
using the original anchors, including all the lower tests.
The argument needs no characterisation of the extra tops
containing $z_0$.

## 4. Strict improvement over counting neighbours

For a connected example on $0,\ldots,9$, take edges
$$
        01,03,05,12,18,24,26,29,38,47,59,67,78.
$$
The three tops at $b=5$ are $13456,13469,04689$, with labels
concatenated. Use $A=34$, $A'=16$. There is no independent
top transversal outside them. Indeed the three projections are
$5,9,089$ and $59$ is an edge. The lower traces outside the
anchors are $027,257,028,258,079,089$.

Take $B=A$, $T=A'$, $Y=X=089$, $V=25$. The only top missing
$Y$ contains $4\in B-M$. Here $M=12357$, $M-F=37$ and
$M\cap F=125$. Every individual pivot sees a forbidden neighbour.
Even the injection $0\mapsto5,\ 8\mapsto1,\ 9\mapsto2$ exists.
But $12$ is an edge, so the residual rank is only two. With
$U=37$ the exchange gives $W=0489$ and all six lower traces are
covered. This is an abstract example, with no claim of a host
realisation. It also admits abstract opposite rows $D=A,D'=A'$
and a compatible $E=02$ for the old bare neighbour.

## Checks

[exchange.py](exchange.py) tests every labelled triangle-free
graph on four through six points. For every nonempty independent
$X$ and independent $U\subseteq N(X)$ passing (1), it verifies
the gain on every eligible trace. Separately it takes every pair
of disjoint anchors with no outside independent top transversal,
$B=A,T=A',X=Y$, all disjoint outside pairs $Y,V$ and the entire
available neighbourhood for $U$ when independent. It constructs
the graph and checks its cap and induced exterior directly in all
2,880 successful cases. It checks the ten-point example separately.
