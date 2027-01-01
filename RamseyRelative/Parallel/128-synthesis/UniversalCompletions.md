# One completion against simultaneous local returns

Fix the recipient before measuring the payment. If it receives little
from one source, then outside a small exceptional set **every small
group** must admit a common defence against all its safe returns,
for **every** pattern of source omissions. The defence can depend on
the group and pattern. Different users of a group cannot choose
different defences.

The proof runs in the other direction. Pick many groups whose proposed
omissions force a gain. Combine their omissions, complete once, and
choose the profitable returns only then. The groups can share the same
deleted contacts. Only the points that a group needs kept require
protection.

## 1. The local game

Use [RecipientSwaps §1](RecipientSwaps.md). In a four-clique-free graph
of safe rank $C$, take a maximum $R$ and a disjoint safe $T$ of size
$C-d$. All ranks $s$ below avoid the original bare edges and triangles,
even after restriction. Write
$$
 h=\max_{Y\subseteq T}(p(Y)-|Y|-d)_+,\qquad
 p(Y)=C-\max\{|A|: A\subseteq R,\ Y\cup A\text{ safe}\}.
$$
Clean $R$ by reserving two disjoint remaining blockers of an owner in
$T$ at each step until impossible. The owners of $l$ steps require
$2l$ omissions and number at most $l$, so the reserved set $Z$ has
size at most $4(h+d)$. Put $R'=R-Z$. Whenever $t\in T$ has blockers
on $R'$, they have a common point $c_t$ since an intersecting family
of singletons and pairs without a common point contains a triangle
in the link. Call $r\in R'$ free if $T+r$ is safe.

Take any group $X$ outside $R\cup T$. Write $P=N(X)\cap R'$ and
$L=N(X)\cap T$, using union neighbourhoods. For **any** $D\subseteq T$
put $K=T-D$. A defence is a set $B\subseteq P$ satisfying

1. $K\cup B$ is safe.
2. Every free $r\in B$ is named by some $t\in D$, meaning $c_t=r$.
3. $s(K\cup B\cup X)=|K|+|B|$.

Allow the common points to be chosen adversarially for each test,
with the cleaning fixed. In particular a failure for just one choice
counts. Clause 3 tests all exchanges, including deleting some contacts
and inserting more users than contacts lost. It is equivalent to
$$
                   s((L-D)\cup B\cup X)=|L-D|+|B|.                 \tag{1}
$$
Indeed the untouched part of $K$ has no neighbour in $X$ and can
always rejoin a subset of the safe base with new users.

When searching for a failure we can replace $D$ by $D\cap L$.
This tightens the first two requirements and leaves (1) unchanged.
The game does not require a defence to extend to a largest completion.

## 2. A finite simultaneous return theorem

Let $q,a\ge1$ and consider groups of size at most $q$ with
$|P|,|L|\le a$. Put
$$
 g=2a+\binom a2,\qquad b=C(q+g+a),\qquad f=h+2d+|Z|.
$$
For **any** list of $m$ pairwise vertex-disjoint failing groups,
$$
                    \boxed{\lceil m/(2b+1)\rceil\le f.}            \tag{2}
$$
In particular deleting at most $q(2b+1)f$ outsiders from consideration
leaves all such groups defended for every pattern. Take the union of
a maximal disjoint list. No graph edges or supports are changed.

**Guards.** Record a failing pattern $D_i\subseteq L_i$ and its
choices for each group. To preserve clause 1, for each $r\in P_i$
blocked on $T-D_i$ keep one actual blocker there. For each pair
in $P_i$ making a triangle with a point of $T-D_i$ keep one such
point. The union $G_i$ of these guards has size at most $g$.
If $D_i\subseteq D$ and $G_i\cap D=\varnothing$, every subset
of $P_i$ safe with $T-D$ was safe with $T-D_i$. A forbidden clique
lost on enlarging the deletion would project to one or two points
and its chosen witness still forbids that projection.

Draw arcs from $i$ to other groups $j$ if

* $X_j$ meets $N(X_i)$,
* $D_j$ meets $G_i$, or
* some $t\in D_i$ names a point of $P_j$ under group $i$'s choices.

Every neighbourhood is safe, hence degrees are at most $C$.
Each guard sees at most $C$ disjoint groups deleting it and each
name sees at most $C$ groups using it. Thus outdegree is at most
$b$. The underlying graph and all induced subgraphs have average
degree at most $2b$. Greedily take an independent sublist $I$ of
size at least $\lceil m/(2b+1)\rceil$. One can use any larger
compatible sublist instead.

**Pay once.** Set $D=\bigcup_{i\in I}D_i$, $Y=T-D$. For each
$t\in D$ use the name from any group deleting it if defined.
Complete $Y$ by a largest compatible $A\subseteq R$. Drop $Z$
and all free entrants in $A-Z$ unnamed by $D$. These latter points
can all return to the full $T$ together. A conflict with one is
excluded by freedom, and a conflict with two must use a deleted
$t$ by safety with $Y$, hence its common point was named.
There are at most $d$ such drops. The remaining $A_0$ satisfies
$$
            |Y|+|A_0|\ge C-d-h-|Z|-d=C-f.
$$

Now $B_i=A_0\cap P_i$ satisfies clause 1 for the original pattern
by the guards. A free point in $B_i$ can only have been named
by group $i$ by the last arc rule, so clause 2 holds too.
Failure gives a strict gain in (1). Shrinking $L_i-D_i$ to
$L_i-D$ preserves that gain, since deleting a point reduces rank
by at most one. Thus we can drop some current neighbours of $X_i$
and insert strictly more points of $X_i$.

Make all these changes together. Drops count only once. A new
forbidden clique cannot use users of different groups by
anticompleteness. Within one group all contacts of any inserted
user in the base were tested, and other drops only help.
The result has size at least $C-f+|I|$, proving (2). In fact
the sum of the local rank surpluses in the realized traces is at
most $f$, with credit also for repeated drops.

**Fixing a global pattern buys a single response.** For any one
$D$ and naming, construct $A_0$ as above. Among all groups of size
at most $q$ giving a strict gain on $Y\cup A_0$, take a maximal
list of pairwise disjoint, mutually anticomplete groups. Its length
is at most $f$ by the same simultaneous return. Excluding their
closed neighbourhoods costs at most $q(C+1)f$ outsiders. On the
remaining pool the **same** $A_0$ defends every group of size at
most $q$ by restriction, with no contact bound. This also works for
a list of $j$ prescribed global patterns at cost $jq(C+1)f$, with
one response per pattern. Here the excluded pool can depend on
the list. In (2) it is chosen before any pattern is specified.

## 3. Growing groups in the original record packing

Suppose $n>M(C)=\Omega(C^2/\log C)$ at a least failing cap and
$h+d=O(C^{1-\epsilon})$ for this comparison, $0<\epsilon<1$.
For example the deficit alone is $O(\sqrt{C\log C})$ for an
intrinsic maximum outside $R$ by [RankLoss](RankLoss.md).
The bound on $h$ is an additional hypothesis.

Keep users with at most $\log^2 C$ neighbours in $R\cup T$.
This loses $O(C^2/\log^2 C)=o(n)$ by degree sum. Take
$q=\lfloor C^\beta\rfloor$ for $0<\beta<\epsilon/3$ and
$a=\lceil q\log^2 C\rceil$. The further exceptional set in (2)
has size $O(C^{2-\epsilon}q^3\log^4 C)=o(n)$. On the same
remaining exterior every group of at most $q$ users passes,
simultaneously over all patterns and choices of names.

Run [SharedCapacity §2](SharedCapacity.md) on these users for
any allowed partition of $R$. Its maximal packing proof uses only
a positive-density pool, since the request bound applies to any
subset. Hence [physical extraction](RecordSplits.md) still supplies
$\Omega(C/\log\log C)$ disjoint records. **Any** sublist using
at most $q$ outsiders in total has one defence per pattern against
all subreturns from its union, including returns mixing records.
For a fixed pattern the same defence also works upon restricting
to fewer users and their visible contacts by (1). No assertion
of consistency across different patterns is needed.

Alternatively prescribe $j$ global patterns in advance. Whenever
$jq\log C=o(C^\epsilon)$, the fixed-pattern exclusion above is
$o(n)$. Pack anew after that exclusion. For each pattern one
actual response now defends **all** sublists in the size range,
even though the packing can be much larger than that range.
This does not guarantee a defence against the whole packing at once.

## 4. A strict joint obstruction

Here is a local control on safe shores. Make two disjoint wheels
with centres $x,y$ and rims alternating $r_i,t_i$ in cyclic order
for $i$ modulo four. In each add chords $r_0r_2,t_0t_2$.
Put the $r_i$ on the recipient side and the $t_i$ on the source
side. Give $r_it_i$ two new recipient tips and $t_ir_{i+1}$
one new source tip, each adjacent only to its edge ends.
Finally join the two copies of $r_0$ by an edge with one new
source tip $w$. There are no other edges.

In [PrescribedCompletion](PrescribedCompletion.md) the entire rim
is forced into the nominated graph. Each $t_i$ names $r_i$ and
each $r_{i+1}$ has just the blocker consisting of $t_i$ and its
extra source tip. Alternation of omissions around the rim fails
one of the chords. Neither centre passes that insertion test.

Each singleton here admits a defence for **every** deletion.
If no rim source is deleted, the source chord blocks the centre.
If some but not all are deleted, take $r_{i+1}$ at a transition
from deleted $t_i$ to retained $t_{i+1}$. Its sole blocker was
hit and the next rim edge blocks the centre. If all are deleted,
take the recipient chord ends. All rim recipient points are nonfree.
But delete all eight rim sources while retaining $w$. Blocking
both centres now requires both recipient chords, forbidden together
by the triangle at $w$. This forces a joint gain. The control tests
the logic only, without assuming maximum shores or Ramsey order.

[Checks](universal_completions.py) verify the control and the
combined return on finite graphs. The theorem yields a comparative
payment when many groups fail. Even a large comparative payment
still needs a cap-preserving construction to give an order gain.
