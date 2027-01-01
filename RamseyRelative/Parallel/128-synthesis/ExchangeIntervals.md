# Maximal exchanges throughout a prescribed overlap interval

Fix **any** maximum $T$ at the least failure of comparison. For
every fixed $0<\alpha<\beta<1$ and sufficiently large cap $C$,
there are
$$
 \exp\!\left(\Omega_{\alpha,\beta}
        \left(\frac{C}{\log C\,\log\log C}\right)\right)
$$
inclusion-maximal safe sets $F$ omitting between $\alpha C$
and $\beta C$ points of $T$. They may all have the **same**
omission count and the **same** deficit. For each ordered pair
of different members,
$$
             |(F'-F)\cap T|=\Omega_{\alpha,\beta}(C/\log\log C).
$$
The separation is certified by whole original forbidden cliques.
The argument allows an exterior selection with internal edges,
and handles blockers requiring two exterior points.

This gives unconditional dispersion of maximal sets at linear
budgets. It does not ensure small deficit relative to the
omission count. In particular the middle intervals could still
be empty at the near-maximum depth in [MixedReturns](MixedReturns.md).

## 1. A finite theorem for one pair of safe sets

In a four-clique-free graph freeze its bare edges and triangles
as conflicts. Let $T$ be a maximum safe set of size $C$, and let
$S$ be safe, disjoint from $T$, with
$$
               |N(v)\cap T|\le L\quad(v\in S),\qquad L\ge1.
$$
For $A\subseteq S$ put
$$
 f(A)=\min\{|D|:D\subseteq T,\ (T-D)\cup A\text{ is safe}\}.
$$
It is the transversal number on $T$ of the conflicts in $T\cup A$
projected onto $T$. Each projection has one or two points. Retain
an actual source clique for each use of a projection. We have
$$
 |A|\le f(A),\qquad 0\le f(A+v)-f(A)\le L
$$
by the cap and by dropping the neighbours on $T$ of the new
exterior point. For a minimum cover $D_A$, **every** safe
extension $F_A$ of $(T-D_A)\cup A$ has $T-F_A=D_A$.
Restoring even one omitted point would contradict minimality.

Take integers $j\ge0$, $w\ge4L$ with $f(S)\ge j+w$. Define
$$
       k=\lceil\log_2(8LC/w)\rceil,\qquad h=w/(4k).
$$
There is a nonempty family of exchanges of order at least
$$
                \left\lfloor \exp(h/(512L))/4\right\rfloor          \tag{1}
$$
with $j\le f(A)\le j+w$. For any two different members in
either order there are at least $h/16$ conflicts in $T\cup A$
whose projections are pairwise disjoint and avoid $D_B$.
In particular
$$
             |D_A-D_B|\ge h/16,\qquad
             |A-F_B|\ge h/(16L).                                    \tag{2}
$$
Indeed each projection must meet $D_A$, and since $F_B$ retains
every point of each projection it must miss an exterior point
of the clique. Each exterior vertex occurs at most $L$ times
by disjointness of the projections. Greedy packing even retains
at least $h/(32L)$ whole vertex-disjoint cliques per comparison,
since a chosen clique uses at most two exterior points. The
cliques can depend on the ordered pair. Maximal extensions can
be taken after all choices.

## 2. Halving until the price drops

Order $S$ arbitrarily. Take the first prefix $P$ with $f(P)\ge j$,
using the empty prefix at zero. Continue to the first prefix
$P\cup U$ with price at least $j+w-L$. The increment bound gives
$$
         f(P)\le j+L,\quad f(P\cup U)\le j+w,\quad
         f(P\cup U)-f(P)\ge w/2.
$$
Hold $P$ fixed. For a current $U$ sample $X\subseteq U$ by
independent fair coins. Call a draw cheap if
$$
                    f(P\cup X)\le f(P\cup U)-h.                    \tag{3}
$$
At some stage the probability of a cheap draw is at least $1/4$.
Otherwise there is always a noncheap draw with $|X|\le |U|/2$,
by symmetry. Replace $U$ by that draw. After $k$ steps the price
above $f(P)$ would exceed $w/2-kh=w/4$, although it is at most
$LC/2^k\le w/8$. This proves the claim. Fix the successful
stage and use its one $P,U$ for the entire family.

## 3. Two cheap halves have different obligations

Fix any cheap $Y$ and its minimum cover $D_B$ for $B=P\cup Y$.
In $T\cup P\cup U$ keep all conflicts whose projections avoid
$D_B$. Their projected transversal number is at least $h$,
since any cover together with $D_B$ pays the full price.
A maximal disjoint packing of projections therefore has size
$m\ge h/2$. Each chosen source needs one or two points of $U$
outside $P$ (at least one outside $Y$), and becomes a conflict
in $T\cup P\cup X$ with probability at least $1/4$.

For clarity, the number $Z$ of activated sources satisfies
$$
                       \Pr(Z<m/8)\le e^{-m/(64L)}.                  \tag{4}
$$
Colour sources sharing a coin differently. At most $2L$ colours
suffice greedily since each coin occurs at most $L$ times.
Within a colour the indicators are independent. For $q=2L$
colours, including empty ones, Hölder applied to their exponential
moments gives
$$
 \mathbb E e^{-uZ}\le
 \exp\left(-\frac{m}{4q}(1-e^{-qu})\right).
$$
Use $u=(\log 2)/q$ and Markov to get (4). If $L$ is given as
a real bound, use its integer part in the colouring and the
weaker displayed estimate.

Conditioning $X$ to be cheap costs at most a factor four in (4).
Draw the number in (1) of independent cheap samples, using at
least one sample. If there are at least two, the union bound
over ordered pairs costs at most
$4(\exp(h/(512L))/4)^2\exp(-h/(128L))<1$.
Thus every ordered pair can have at least $m/8\ge h/16$
activated sources. This proves (1)–(2) and also rules out
duplicate draws in the family.

## 4. Supply at actual first-failure order

Let $n>M(C)$ at the least failing cap, with $M$ the triangle-free
Ramsey order at independence at most the argument. Fix $j,w$
with $j+w\le (1-\xi)C$ for fixed $0<\xi<1$. Write $b=j+w$.
After excluding $T$, any common veto $Y$, and all outsiders
with more than $L$ neighbours in $T$, we can take disjoint sets
$S$ of size $b$ until the remainder has at most $M(b-1)$ points.
Indeed otherwise smaller-cap comparison gives another such
selection intrinsically and hence originally. Neighbourhoods
are safe, so total incidence at $T$ is at most $C^2$. Thus
for the number $l$ taken,
$$
         lb\ge n-M(b-1)-C-|Y|-C^2/L .                              \tag{5}
$$
Each works in §1 since $f(S)\ge b$. Disjoint union gives
$n-M(b-1)>M(C-b+1)$. By [Ramsey growth](RankLoss.md), taking
$L=\lceil K_\xi\log C\rceil$ sufficiently large and allowing
$|Y|\le c_\xi C^2/\log C$ with sufficiently small constant
gives $lb=\Omega_\xi(C^2/\log C)$. No four-clique-free independence
estimate or regularity of Ramsey jumps is used.

Take $j=\lceil\alpha C\rceil$, $j+w=\lfloor\beta C\rfloor$.
Every one of $\Omega_{\alpha,\beta}(C/\log C)$ disjoint
exterior sets therefore supplies the stated family. Passing
to a common omission count and deficit within each family
costs at most $(C+1)^2$. The extensions may overlap, but
all exterior evidence for (2) stays in the family's own $S$.

## 5. Which dispersion this forces

Starting at $j=0$ with $w=\lfloor\epsilon C\rfloor$ for any
fixed $0<\epsilon<1$, all the maximal extensions have deficit
at most $w$. A cover of their traces on $T$ by symmetric
difference balls of radius less than $h/16$ needs at least
(1) balls, since full pair distances are at least $h/8$.
This rules out one source of apparent dispersion, merely
taking subsets of the same maximal set. The scale and exponent
are smaller than the first alternative of
[ExtensionPacking](ExtensionPacking.md), so its second
alternative has not been eliminated.

For comparison [ExchangeFamilies](ExchangeFamilies.md) gets
stronger separation at polynomially sublinear budgets from
independent labels with disjoint neighbourhoods. Here no such
extraction is needed. The factor $k$ measures how slowly
the cover price can decrease under repeated halving. The
remaining loss in (4) allows a single entrant to control many
disjoint projections. Neither estimate pays for the gap
between $f(A)$ and $|A|$, which bounds the deficit from above.

## 6. Why one pair need not give linear trace separation

There are triangle-free examples with two disjoint independent
maxima $T,S$ of size $C$, $L=O(\log C)$, where **all** maximal
independent sets together have their omission traces on $T$
within $o(C)$ of only $O(\log\log C)$ prescribed sets. Thus
the finite hypotheses of §1 alone cannot force exponentially
many traces at fixed positive relative distance.

Let $m=\lfloor\log_2\log C\rfloor$ and partition $T$ into $m$
as equal as possible layers numbered $0,\ldots,m-1$. Put a
perfect matching across $T,S$. For each layer $i$ add the
restrictions to that layer of $2^i$ independent uniform perfect
matchings across the full shores. Suppress duplicate edges.
The first matching certifies the cap and each point of $S$
has at most $2^m$ contacts. An independent selection maximal
under inclusion with exterior part $A\subseteq S$ omits exactly
$N(A)$ from $T$.

For $p=|A|/C>0$ call layers with $2^i\ge4m/p$ high. Simultaneously
for every $A$, fewer than $\lceil C/m\rceil$ points of its high
layers can be missed in a suitable realization. Indeed for any
prescribed set $B$ of that size inside these layers the probability
of missing it is at most
$$
 \prod_i (1-p)^{2^i|B_i|}
 \le \exp(-4m|B|)\le e^{-4C},
 \qquad B_i=B\cap T_i .
$$
This uses sampling without replacement in each independent
matching. Here factors for empty $B_i$ are one. Union bound
over at most $4^C$ choices.

On the low layers with $2^i\le1/(mp)$, at most $3C/m$ points
are reached altogether. Indeed the added matchings reach at
most $pC\sum_{\rm low}2^i\le 2C/m$, and if any such layer
exists then $pC\le C/m$ for the first matching. Only
$O(\log m)$ intermediate layers remain. Hence each omission
trace differs from its high suffix on at most $O(C\log m/m)$
points, including the empty trace by using the empty suffix.
For any fixed positive relative separation there are at most
$m+1$ possible members of a separated family for large $C$.

This control has order $2C$. It isolates a limitation of the
one-pair argument. The many disjoint exterior choices in §4
are additional information at Ramsey order.

[Finite checks](exchange_intervals.py) accompany the proof.
