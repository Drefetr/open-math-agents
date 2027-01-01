# Protecting a joint insertion price at several sampling rates

[PacketOwners](PacketOwners.md) forces a linear payment for an
independent set. Its extension could lose the whole payment.
Here we obtain a payment **after subtracting both deficits** or a
matching of actual mixed triangle witnesses at almost every
exterior point. The latter conclusion applies to every choice
of the nominations below. We also get a linear payment after
deductions in the bare-contact case of §5.

The main change from [ProtectedPayment](ProtectedPayment.md) is
that one owner may supply many blocks. Its support on the other
side can overlap every other owner's support. We protect the
joint price directly, paying a disputed point just once.

## 1. Setup and result

Let $G$ be four-clique-free of safe rank $C$. Safety excludes
original bare edges and triangles. For safe $F$ write $d_F=C-|F|$,
and for safe $X$ disjoint from $F$ let $c_F(X)$ be the fewest
omissions from $F$ permitting insertion of $X$. A blocker at $x$
on $F$ is a bare neighbour or a pair forming a triangle with $x$.

Fix disjoint safe $S,T,R$. The desired conclusion at margin $H>0$
is a pair of disjoint safe sets $V,E$ and $Y\subseteq V$ with
$$
                     c_E(Y)-|Y|-d_V-d_E>H.                        \tag{1}
$$
In particular (1) gives an extension score greater than $H$ on
$E$, since a largest extension through $Y$ has deficit at most
$d_V$. The reference $E$ may be a mixture.

Write $l=\log C$, $t=\log l$. Suppose $n\ge M(C)$ at Ramsey order
and the three deficits are $O(\sqrt{C l})$. At a least failure
one can take any maximum $S$, then successive intrinsic maxima
off the earlier sets by [smaller-cap comparison](ProtectedPayment.md#5-consequences-at-ramsey-order).
For each fixed $\epsilon>0$ there are $A,c>0$ such that for
large $C$, either (1) holds with $H=C/t^A$, or the following
holds.

* Trim $S,T$ by the cleaning below and make the common nominations
  $P$. Even after setting aside up to $H$ additional points in
  each cleaned side and choosing nominations afresh, all but
  $\epsilon n$ exterior vertices $x$ have a **matching of size
  at least $c l/t$** in $P[N_G(x)]$.
* Each matched edge is the spine of an induced diamond with
  exterior tip $x$ and a tip in the retained sides. The spines
  are disjoint for a given $x$. Internal tips can repeat.
  In §5 we also extract $\Omega(H)$ completely vertex-disjoint
  diamonds with many choices of exterior tip. At a least failure,
  §6 packs $\Omega(M(\lfloor H\rfloor))$ diamonds disjoint outside a
  fixed maximum by changing the comparison sets.

The exceptional vertices may depend on the exclusions and the
nominations. The asymptotic argument inherits the Davies et al.
preprint input in PacketOwners. Sections 2 and 3 are finite.

## 2. Charging a point once

Assume (1) fails and put $D=H+d_S+d_T+d_R$. Every $B\subseteq S$
has $c_T(B)\le |B|+D$, and conversely. As in ProtectedPayment,
while some point of $S$ has two disjoint blockers on the remaining
$T$, remove both blockers. After $j$ steps their at most $j$
owners need at least $2j$ omissions on $T$, so $j\le D$.
Clean $S$ in reverse using all of $T$. Each side loses at most
$4D$ points. Further exclusions are allowed. Call the remaining
sides $S',T'$ and put $g=|T-T'|$.

Each owner on either remaining side with any blocker on the
other nominates one common point of all its blockers. Such a point
exists because an intersecting family of singletons and pairs
without one would give a triangle in a link. Use the undirected
union $P$ of the nominations, with at most $2C$ edges.

Fix an independent $X$ outside all three bases and any collection
of $m$ pairwise disjoint blocks in $S'$, each a blocker of some
specified $x\in X$. Let $B$ be their union. Put
$$
 L=N_G(X)\cap T',\quad Q=L\cap N_P(B),\quad K=L-Q.
$$
Then
$$
                 \boxed{m\le55(3D+2g+|Q|).}                       \tag{2}
$$
Repeated owners, and multiple nominations meeting the same paid
point of $Q$, entail no further charges.

**Protection.** For a block, list each pair $zt$ in $T'$ with
$t\in K$ such that $szt$ is a triangle for some point $s$ of
that block, where $z$ is the nomination of $s$. Indeed every
triangle with $s$ and a point of $K$ on the opposite side has
this form when both other points are in $T'$, since $s$ cannot
nominate into $K$. No point of $K$ has a blocker contained in
$B$ by its own nomination. Thus these pairs are the only threats
involving $K$. Per block there are at most two centres $z$ outside
$K$. A point $t\in K$ cannot be threatened through both points
of one block: that pair is an edge, hence would be a blocker
of $t$ contained in $B$.

Set aside $Z\subseteq T'$ and restrict the lists to $T'-Z$.
Take $b$ blocks whose surviving threats can all be covered by
centres outside $K$, each with a witness pair using that centre,
the witness pairs pairwise disjoint. Use $B_0$ for these blocks'
union. Insert $B_0$ into $T'-Z$ at minimum omission cost
$\le |B_0|+D$. Undo all omissions in $K$ and omit the covering
centres instead. Each newly omitted centre refunds a distinct
previous omission at its witness partner. Every new conflict
would use a restored point and was covered. The resulting safe
set $W$ satisfies
$$
 d_W\le d_T+g+|Z|+D,\qquad
 c_W(X)\ge b+c_T(X)-g-|Q|-|Z|.
$$
Indeed the blocks charge $b$ on $B_0$, disjoint from $K-Z$.
On $T$ every blocker of $X$ lies in $N_G(X)$ because $X$ is
independent. Restricting to $K-Z$ loses at most the displayed
number of points.

Insert $X$ optimally into $T$ and compare with $R$ in (1).
Then insert it into $R$ and compare with $W$. These are disjoint
comparisons and give
$$
 c_R(X)\le c_T(X)+D,\qquad
 c_W(X)\le c_R(X)+H+d_R+d_W.
$$
Consequently $b\le r+2|Z|$ for $r=3D+2g+|Q|$.

**Three applications.** Greedily reserve two disjoint threat
pairs per block, disjoint also across chosen blocks. They certify
both centres, hence at most $r$ blocks were chosen. Remove those
blocks and set aside the at most $4r$ endpoints. Every surviving
nonempty list is now a star with a centre outside $K$: a star
requiring two different centres at a common $K$-end was excluded
above. Greedily reserve one disjoint pair per further block.
At most $9r$ blocks are chosen. Remove them and add their endpoints
to $Z$, now of size at most $22r$. The remaining lists are empty,
so there are at most $45r$ further blocks. This proves (2).

## 3. Sampling whole owners

Suppose the independent family is $J$ and its assigned disjoint
blocks total $m>0$. Write $B_x$ for the union owned by $x$.
For $z\in T'$ let
$$
 A_z=\{x:z\in N_P(B_x)\},\qquad
 R_z=J\cap N_G(z),\qquad a_z=|A_z|,\quad r_z=|R_z|.
$$
Write $a=\sum a_z\le2C$, $r_*=\sum r_z$ and
$s=\sum |A_z\cap R_z|$. A self-incidence in $s$ needs a nominated
edge with **both** ends seeing the same owner.

Select whole owners independently at rate $p$ and keep all their
blocks. For a point to be charged in $Q$, either a self-incidence
is selected or distinct owners from its two lists are selected.
The latter probability is bounded by each of $1,pa_z,pr_z$
and $p^2a_zr_z$. Thus (2) implies
$$
 m/55\le (3D+2g)/p+s+
          \sum_z \min(1,pa_z)\min(1,pr_z)/p.                     \tag{3}
$$
For $p=2^{-j}$ sum the last term over any $j=0,\ldots,L-1$.
For positive $a_z,r_z$ the sum is at most
$a_z(6+\log_2(1+r_z/a_z))$: below $1/\max(a_z,r_z)$
sum a geometric tail, above $1/\min(a_z,r_z)$ sum another,
and between them use $\min(a_z,r_z)$. When $r_z<a_z$ one can
also increase $r_z$ to $a_z$ first. Zero terms need no charge.
Concavity gives
$$
 \boxed{\quad m/55\le 2^L(3D+2g)+s+
         \frac{a}{L}\big(6+\log_2(1+r_*/a)\big).\quad}           \tag{4}
$$
Use zero at $a=0$. The last numerator increases in $a$.
This is where allowing a common payment changes the scale:
counting ordered pairs of competing owners would lose the two
saturation factors in (3).

## 4. From packet owners to many nominated edges at each tip

Suppose for a given cleaning, exclusions and nominations that
$\epsilon n$ exterior points each admit a vertex cover of
$P[N_G(x)]$ of size below $\kappa l/t$. We specify the small
constant $\kappa$ below. By the $C^2$ contact bound into $T$,
retain at least half this region with at most $K l$ neighbours
in $T$ each, for fixed $K=K(\epsilon)$.

Use [PacketOwners §1](PacketOwners.md) in this region against $S'$.
Its deficit is at most $d_S+4D+H=o(C)$ for any fixed $A>0$.
Obtain independent $J$ of size $\Theta(Ct/l)$ with at least
$b l/t$ disjoint blocks per owner for fixed $b>0$. The constants
here depend on $\epsilon$, independently of $\kappa,A$.
At each owner discard every block touching the $S'$ part of
its chosen cover. With $\kappa<b/1000$ this leaves $m\ge c_0 C$
for fixed $c_0>0$. Every self-incidence now uses the $T'$ part
of that owner's cover. Therefore
$$
               s\le |J|\kappa l/t\le m/500,\qquad r_*=O(Ct).
$$
Use $L=\lceil K_1\log_2 t\rceil$ in (4). Since $a\le 2C$,
take $K_1$ sufficiently large that the last term is at most
$m/500$. Choose $A>K_1+1$. Now $D,g=O(H)$, so even the first
term is $o(C)$. This contradicts (4). Endpoints of a maximal
matching form a cover, proving the asserted matching bound.

The calculation uses **one** selected set in each comparison,
including the full price on the opposite base. The rates in (3)
are alternative trials. No evidence from different trials has to
be compatible in one selected set.

## 5. Two consequences

**Actual tips.** Apply §4 with a smaller exceptional fraction,
say $\epsilon/4$ for $0<\epsilon<1$. For any given exterior pool
of size at least $\epsilon n$, discard nominated edges with
fewer than $\lambda C/t$ common neighbours in that pool. At
most $2\lambda C^2/t$ edge-tip incidences are lost. Since
$n=\Omega(C^2/l)$, for sufficiently small fixed $\lambda>0$
all but $\epsilon n/2$ points in the pool retain a matching of
size $\Omega(l/t)$. The surviving spines themselves have matching
number $\Omega(C/t)$: a vertex cover must pay for
$\Omega(nl/t)$ incidences of these per-tip matchings, and each
cover point sees at most $C$ tips and pays at most once per tip.

Each such edge has an internal witness triangle. A nomination
from a bare singleton could not have the exterior tip, so use
the original pair blocker containing the nominated point.
The internal and exterior tips are nonadjacent by four-clique
exclusion. For disjoint **whole** diamonds, successively set aside
the three used internal vertices per step and repeat the nomination
test on the remaining sides, using the same initial cleaning.
The pool can be kept fixed. For $\lfloor H/3\rfloor$ steps at
most $H$ points per side have been excluded and fewer than
$\lambda C/t$ exterior tips used, since $A>1$. This gives
$\Omega(H)$ vertex-disjoint induced diamonds. The per-tip
matching alone would not imply disjoint internal witnesses.

**A linear extension score from bare contacts.** Suppose $S$ has
at least $\alpha C^2$ originally bare contacts to the exterior
for fixed $\alpha>0$. Then (1) holds for $H=c_\alpha C$ for
a sufficiently small constant $c_\alpha>0$, with no use of
PacketOwners. Assume failure and clean as in §2 with no further
exclusions. At least $\alpha C^2/2$ such contacts remain for
small $c_\alpha$, by the degree bound.

More generally it suffices after cleaning to have $\alpha C^2/2$
blocks disjoint **within** each owner, such that no nominated
edge joins that owner's block to any of its neighbours in $T'$.
This holds for a bare singleton, since otherwise its bare contact
would belong to a triangle. Sample exterior owners independently
at rate $1/(8C)$. Discard every owner with a sampled neighbour.
Discard every sampled block touched by another sampled owner's
blocks. Given that an owner was sampled, each of its blocks
survives with probability at least $1-3/8$ by the degree bound
at the owner and up to two block points. Thus expected surviving
$m$ is at least $5\alpha C/128$, while $\mathbb E r_*\le C/8$
by summing degrees from $T$. Remove owners with no surviving
blocks. Since $m\le C$, Markov on $r_*$ gives an outcome with
$m=\Omega_\alpha(C)$ and $r_*=O_\alpha(C)$ simultaneously.
Here $s=0$. Use a sufficiently large **constant** $L$ in (4)
and then take $c_\alpha$ sufficiently small to contradict it.

## 6. An exterior packing at the smaller-cap price

We can vary the second side while keeping **one prescribed
maximum $S$**. Assume the least failing cap and fix a pool
$U\subseteq V(G)-S$ of size at least $\epsilon n$. Adjust the
constants in §4 for exceptional fraction $\epsilon/8$. Write
$H=C/t^A$, $j=\lfloor H\rfloor$ and $b=M(j)$. In the absence
of (1) there are at least $\lfloor b/12\rfloor$ induced diamonds
with the following simultaneous properties.

* The spine joins $s\in S$ to $v\notin S$. One tip is in $U$,
  and the spine has $\Omega_\epsilon(C/t)$ possible tips in $U$.
  The other tip may be on either side of the cut.
* The diamonds are vertex-disjoint **outside** $S$.
  Every point of $S$ occurs at most $\lceil b/j\rceil$ times.

Here $b=\Theta(n/t^{2A})$ and $b/j=\Theta(C/(l t^A))$ by Ramsey
growth. The proof gives a common deletion test. Exclude any
$Z\subseteq V(G)-S$ with $|Z|+2C<b$ and any at most $j$ points
of $S$ from use in the diamond. Take an intrinsic maximum $T$
after deleting $Z\cup S$ and an intrinsic maximum $R$ after
deleting $Z\cup S\cup T$. Both have deficit less than $j$.
Indeed a deficit at least $j$ gives an induced graph of order at
most $M(C-j)$ by smaller-cap comparison, whereas its order is
greater than $M(C)-M(j)\ge M(C-j)$ by disjoint union.
All three sides are originally safe. If that comparison fails on
either actual remainder it gives the smaller-cap contradiction
directly.

The proof of §4 only needs $D,g=O(H)$, so these deficits work
with the same choice of $A$ for sufficiently large $C$. After
cleaning, set aside the excluded points of $S$. Use the tip
argument on $U-(Z\cup T\cup R)$, still of size at least
$\epsilon n/2$ since $b=o(n)$. This supplies a diamond avoiding
both exclusions, with the stated common-neighbour count.

Now put all previously used outside vertices in $Z$ and exclude
points of $S$ at load $\lceil b/j\rceil$. Before $\lfloor b/12\rfloor$
steps the outside cost is at most $b/4$ and there are at most
$j$ excluded base points, since each diamond uses at most two
points there. This proves the packing. The auxiliary sides and
nominations can change between steps. Every packed triangle and
each possible tip is in the same original graph. This does not
give one pair of auxiliary sides witnessing the entire packing.

There is a useful scope restriction. The inserting subset in (1)
can be a subset of one of the original safe sides during cleaning
or the protection test. It need not be independent. When both
sides are independent all these insertions are independent too.
The result does not show a linear score on every prescribed
reference or turn the score alone into an order gain. The
remaining alternative requires high multiplicity of actual
nominated triangle contacts across the same two near-maxima.

[Finite checks](joint_protection.py) test the joint-price
protection, the threat lists, the two sampling charges and the
dyadic sum. The proof is on paper.
