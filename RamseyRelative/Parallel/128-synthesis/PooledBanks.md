# Pooling returns from disjoint banks

[CombiningGroups §4](CombiningGroups.md#4-charging-selected-terminals-without-deleting-the-bank)
allowed the bank to vary with the selection. We can also use
**parts of different banks within one selection**. A bank point
whose blockers are cleared by a common deletion can enter the
return pool. We price joint compatibility in that pool, keeping
track of triangles with one point of the surviving selection.

Section 2 separates this from paying through one bank per
selection by an unbounded order gain. Sections 3–4 give a
supply theorem and the obstruction at Ramsey order. The new
supply uses a positive fraction of the order in disjoint banks.
These are successive frozen maxima, not presumed global maxima.

## 1. One output, adaptive returns

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Original safety excludes original bare edges and triangles.
Fix labels $D$ with bonus $h\ge1$ each and **one** deletion
$Z$ outside $D$. For every originally safe $S$ write
$$
 Y=S\cap D,\quad s=|Y|,\quad d=C-|S|.
$$
Only maximal selections with $hs>d$ need be tested. If
$|Z\cap S|\ge hs-d$ they already fit. Otherwise allow any
temporary omission $U\subseteq S-(Y\cup Z)$ and put
$$
              T=S-(Y\cup Z\cup U),\qquad b=(h+1)s+|U|.
$$
Restrict to $b\le C$. Choose a pool $P$ disjoint from $T$, for example
missing points charged to $Y$ in several banks. It can include
points of $Z$. Keep
$$
                A=\{x\in P:T+x\text{ originally safe}\}.
$$
It suffices to find $b$ members of $A$ simultaneously safe
with $T$. The choice can depend on $S$.

Here is a smaller-cap test for that step. Write $M(j)$ for
the largest triangle-free order at independence number at
most $j$, with $M(0)=0$. Assume smaller-cap comparison below
$C$. List every triangle in $A$ with some edge having a tip
in $T$. Take any transversal $Q$ of this list. Then
$$
                 |A|-|Q|>M(b-1)                                 \tag{1}
$$
suffices. Indeed $G[A-Q]$ has an intrinsically safe $b$-set.
An edge of that set with a tip in $T$ would require a tip
in $A-Q$ as well, contrary to the transversal. Singleton
conflicts were removed in defining $A$. Alternatively an
independent $b$-set in $A$ always suffices, without comparison.

**Order formula.** If all tests succeed, delete $Z$ and
replace each label by $1+h$ independent twins with complete
adjacency over surviving edges. This gives cap at most $C$
and order
$$
                         n+h|D|-|Z|.                             \tag{2}
$$
An intrinsic output selection projects inside some original
maximal safe $S$. It has size at most $|S-Z|+hs$. The return
test proves $|S-Z|+hs=|T|+b\le C$ when needed. Thus the
proof rules out every unpaid excess, without putting the
temporarily returned points into the output. The twin
operation preserves four-clique exclusion.

## 2. A gap between pooling and single-bank terminal hits

Take $a\ge2$ and one label $x$. Use the following disjoint
blocks with additional edges to $x$ only as specified. Number
vertices along each path or cycle starting at 1.

* For each of two banks make $4a$ paths on four vertices
  owned by that bank. Join $x$ to vertex 1 of each.
* For each bank make $4a+1$ pentagons owned by that bank.
  Join $x$ to vertex 1 of each.
* Make $a$ more paths on four vertices, joining $x$ to
  **both** ends of each.

On owned paths the owner takes $\{1,3\}$ and the other bank
takes $\{2,4\}$. Use the same choices on owned pentagons.
On the last paths give the first bank $\{1,3\}$ and the
second $\{2,4\}$. These disjoint banks are maxima. Indeed
the graph is triangle-free and each block contributes at
most two. Without $x$ this attains
$C=2(17a+2)$. With $x$ each last path loses one place, so
the largest size is $C-a+1$. The order $n=76a+11$ lies
below $M(C)$ by disjoint pentagons.

Put $h=9a-1$ and $k=h+1$. Each bank pays exactly
$4a+(4a+1)+a=k+1$ to take $x$. Delete vertex 2 on all
$8a$ owned paths. For any selection containing $x$ temporarily
omit all selected middle vertices on the last paths, costing
at most $a$. Return vertex 1 on every owned path and both ends
of every last path. All are missing bank points adjacent to
$x$, and the $10a$ returns are independent and compatible
with $T$. This pays $b=9a+|U|\le10a$. Formula (2) gains
**$a-1$ vertices** at unchanged cap. Equality in the cap is
attained by taking all copies and maximum available choices
within each block.

For comparison allow a common deletion $Z$ outside $x$ to
claim any selected terminal of a path from $x$ through a
missing neighbour in **one** of the two banks, chosen afresh
per selection. Even dispensing with matching requirements,
demand only $h-d$ distinct such hits on each active selection.
This is weaker than requiring the full single-bank terminal
lists and refund in CombiningGroups. Indeed the kept part
of such lists after refund still supplies that many hits.

On owned paths use $\{2,4\}$, and on last paths use one
middle vertex. On each pentagon with vertex 1 excluded,
choose $\{2,4\}$ or $\{3,5\}$ to avoid a hit at a neighbour
of vertex 1 whenever possible. Together with $x$ these
choices give **one** selection with $d=a-1$ for both banks.
To get $h-d=8a$ hits through either bank, at most $4a+a$
can come from its owned paths and the last paths, at cost
at least one per hit. No other bank's owned block gives it
a first point. Each pentagon hit costs at least two points
of $Z$, since both 2 and 5 must be in $Z$. Thus
$|Z|\ge 2(8a)-5a=11a>h$. This separates the specified
terminal certificate, not unrestricted deletion or other
choices of banks.

## 3. Many banks without identifying extremizers

Assume now $C$ sufficiently large and $n>M(C)$. Put
$g=\log C/\log\log C$, $k=\lfloor g^{1/8}\rfloor$ and
$B=\exp(c\sqrt g/k)$ for sufficiently small fixed $c>0$.
Take $m=\lfloor n/(3C)\rfloor$ disjoint banks $R_i$ by
successively choosing a maximum **originally safe** subset
of the remaining region. Write $V$ for the leftover vertices,
so $|V|\ge2n/3$. Then
$$
       Y\subseteq V,\quad Y\text{ safe}
       \quad\Longrightarrow\quad p_{R_i}(Y)\ge |Y|
$$
where $p_R(Y)$ is the fewest omissions from $R$ permitting
$Y$ to enter. Only the local maximal size matters. There
is a single $I\subseteq V$ of size at least $CB$ and lists
$I_i\subseteq I$ such that

* each label is on at least $m/2$ lists,
* for every nonempty originally safe $Y\subseteq I_i$,
  $p_{R_i}(Y)>k|Y|$.

**Proof.** Draw $\lceil2CB\rceil$ points $X$ in $V$ as in
[CombiningGroups §2](CombiningGroups.md#2-a-sample-with-hereditary-payment-bounds).
For clarity the two changes to the proof are as follows.

1. For $D'\subseteq R_i$ the sets in $V$ fitting beside
   $R_i-D'$ have rank at most $|D'|$ by the local maximum
   property. They have the same projected pair and triple
   description. Thus the large-group estimate there applies
   unchanged at $b_0=C/L$, $L=\exp(c\sqrt g/k^2)$. For each
   size $s\ge b_0$ the failure probability after summing over
   deletions of up to $2ks$ is at most
   $\exp(-\Omega(s\sqrt g/k))$. This absorbs all $m=O(C)$
   banks and all sizes, since $n\le C(C+1)$ by greedy
   independence. Also require $e(G[X])=O(|X|^2\log C/C)$
   by Markov as there.
2. Separately for each bank discard the union of a maximal
   packing of disjoint $k$-cheap groups from its list. By
   the finite combination lemma the fraction lost per list
   is $O(1/(BL)+\sqrt{\log C/L})=o(1)$ uniformly. Delete
   from $X$ only those points lost on more than half the
   banks. Double counting loses $o(|X|)$ points. Restrict
   the lists to what remains.

For any originally safe $S$ and $Y\subseteq I\cap S$, apply
the following assignment **after** seeing $S$. In each bank
and for every original conflict in $R_i\cup(Y\cap I_i)$
pick an edge from a participating label to a point of $R_i-S$.
This is possible since $S$ is safe. Every projection admits
a matching of $k$ copies of each participating label to
distinct points in that bank, by the payment inequality on
all subgroups. Hence each $y\in Y$ has a set $P_y$ of
$$
                        r=k\lfloor m/2\rfloor
$$
missing neighbours, all distinct across the labels, with
actual first conflicts. Different selections need not have
the same assignments. No point in these pools belongs to $I$.

## 4. What obstructs the joint return?

Use maximum order at the least failing cap. Take
$1\le h\le k/(\log\log C)^2$, any nonempty menu $D\subseteq I$
and any $Z$ outside $D$ of size less than $h|D|$. There is
**one** originally safe $S$ with $hs>d+|S\cap Z|$, since
otherwise (2) gains order. For every assignment from §3
to $Y=S\cap D$, let $P$ be the union of its $s$ pools.
Even after any temporary omission of up to $hs$ points
from $S-(Y\cup Z)$, all but
$$
               O\left(\frac{h\log\log C}{k}\right)|P|=o(|P|)      \tag{3}
$$
of the first points have **individual** blockers on $T$.
They are original bare neighbours or pairs completing a
triangle. Thus the obstruction cannot be supplied mainly
by incompatibilities between different banks' returns.

Indeed an independent subset of $A$ fits with $T$ and so has
size at most $C-|T|<(h+1)s+|U|\le(2h+1)s$. For any vertex
set $A$ of independence number $j>0$ in the host,
$$
                          |A|=O(Cj/g).
$$
To see this, take $\lfloor C/j\rfloor$ disjoint copies of
$G[A]$, of total order $N$ and maximum degree at most $C$.
The list of all edges as forbidden pairs has feasible rank at
most $C$. If $N\ge C^{3/2}$ the [mixed bound](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover)
gives $\Omega(gN^2/C)\le CN/2$. Otherwise $N=O(C^2/g)$
already. Divide by the number of copies. Now
$|P|=rs=\Omega(ks C/\log C)$ by the classical Ramsey order
lower bound, proving (3).

**A sufficient common payment rule.** Before imposing maximum
order, fix $D,h$ as above and select $Z$ outside $D$. For
each active maximal $S$ still short after $Z$, choose a bank
assignment and up to $hs$ temporary omissions. It suffices
that at least
$$
             \sqrt{h\log\log C/k}\ |P|
$$
first points have all their individual blockers on $S-Y$
hit by $Z\cup U$. Indeed this fraction beats the bound (3)
for large $C$, so an independent return of size $b$ is
available. Equivalently, the shortage cannot persist. This
pays for the copies even if the freed fraction tends to zero.
Different occurrences of the same label can free different
points. For the deletion search one can simply ask for this
condition or $|Z\cap S|\ge hs-d$ at each active selection,
choosing the less expensive alternative jointly across the
selections. No compatibility of the separate returns with
each other is required.

The same proof allows $|U|\le Hs$ with
$H=\lfloor k/(\log\log C)^2\rfloor$, using $H$ instead of $h$
on the right of (3). Thus even for unit bonuses, all but $o(s)$ labels can
simultaneously reserve $t=\lfloor H/2\rfloor$ distinct first
points each with **whole disjoint second blockers** outside
$Y\cup Z$. Process labels in any order, retaining reservations
even at unfinished labels. At each step use any unused point
of that label with a blocker avoiding all spent vertices. At
the end the spent blocker vertices cost at most $2st\le Hs$.
Put these vertices into $U$. Every unfinished label contributes
at least $r-t$ individually available points, so (3) gives the
claim. The first points are outside $S$, the second blockers
inside it. Other vertices of the first conflicts can repeat.
The reservation size tends to infinity.

The order mechanism in §1 needs an upper bound on a **common**
deletion that releases sufficiently many compatible points
for every unpaid selection. The theorem above exhibits the
opposing requirement in one graph. It does not force such a
deletion or solve the Ramsey comparison.

[Checks](pooled_banks.py) test the conditional return test,
the mixed triangles, assignments and the separation. The
general proofs are on paper.
