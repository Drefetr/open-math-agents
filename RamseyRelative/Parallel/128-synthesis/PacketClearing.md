# When can one permanent deletion replace adaptive packet returns?

There is a conversion at the exact smaller-cap price for a fixed
seed with bare obstructions. Even the copies lost in conversion
fit in the same Ramsey allowance. The proof uses the least failing
cap on a separate induced graph inside the proposed output.

For triangles this conversion fails already at **one unit** of
temporary loss. Sections 3–5 give a family with the packet scales,
a singleton optimizing seed, and order arbitrarily close in ratio
to Ramsey order from below. Even deleting actual supporting tips
is allowed. The separation concerns the **incremental** conversion.
We compute the total bill too.

## 1. One adaptive output

Use a four-clique-free graph $G$ of order $n$ and safe rank $C$.
Safety forbids triangles and bare edges (edges in no triangle).
Take independent $J=A\sqcup X$ with $A$ nonempty. Suppose
$$
 \delta(A\cup B)\ge a+q|B|\qquad(B\subseteq X),
$$
where $\delta$ measures the deficit of the largest originally safe
selection through its argument and $a,q$ are nonnegative integers.
[PacketOwners §6](PacketOwners.md) gives this for its optimizing
seed, and [PacketRank](PacketRank.md) permits any $A$ with
$a=q|A|-p\ge0$. Direct knowledge of $\delta$ can do better.

Delete $D$ outside $J$. Replace $x\in X$ by $1+q$ independent
copies and $i\in A$ by $m_i\ge0$ independent copies, retaining all
adjacencies between surviving fibres. Let $H$ be this output,
$L$ all seed copies, $l=|L|$, and put
$$
 h=|A|+a,\qquad k=|D|+|A|-l-q|X|.
$$
Then $h\le C$ and $|H|=n-k$. For an intrinsically safe $T$ of
$H$ erase its seed copies and project to originals $U$. Let
$c(U)$ be the minimum number of points to omit from $U-X$ to
adjoin all of $A$ in $G$. These are temporary omissions. Define
$$
 w=\max_T\bigl(|T\cap L|+c(U)\bigr),\qquad d=h-w .
$$
This version requires the comparison on **all** safe selections.
In particular $l\le w$. For $d\ge0$ the cap of $H$ is at most
$C-d$. Indeed $U$ is originally safe by projection, and with
$B=U\cap X$ we have
$$
 |U|-c(U)+|A|\le C-a-q|B|,\qquad
 |T|\le |U|+q|B|+|T\cap L|.
$$
The copy operation preserves four-clique-freeness. With
$M(t)$ the maximum triangle-free order at independence number at
most $t$, write $\Delta_j(t)=M(t)-M(t-j)$. At a first failure
$n>M(C)$, a funded output here means $k<\Delta_d(C)$ for $d>0$
or $k<0$ for $d=0$ under maximum order. We give no credit for
an order tie. This is a specialization of
[ActiveClearings](ActiveClearings.md).

## 2. The conversion

Assume $w<C$ and comparison at every smaller cap. Put $H_0=H-L$.
Let $P$ consist of the surviving originally bare neighbours of
$A$. They are outside $J$. On the remaining exterior points list
the edges $uv$ with an original tip in $A$ and **some tip in**
$H_0-P$. These are the only pair obstructions after clearing $P$.
Let $b$ be the intrinsic safe rank of $H[L\cup P]$.

**Theorem.** With no listed edges, full clearing at drop $h$
preserves any strict funding of §1. More generally, take a set $Z$
of additional exterior points outside $P\cup J$ such that each
listed edge loses an endpoint or loses **all** its remaining tips
in $H_0-P-Z$. It suffices that
$$
                    |Z|\le \Delta_w(C-d)-M(b).                    \tag{1}
$$
One can replace $M(b)$ here by the actual $l+|P|$.

Indeed every intrinsically safe selection in $H[L\cup P]$ is safe
in $H$. Every selected point of $P$ must be omitted to adjoin
$A$, so $b\le w$ and
$$
              l+|P|\le M(b)\le M(w)\le\Delta_w(C-d).
$$
The first inequality is smaller-cap comparison, the last disjoint
union since $C-d\ge w$. Now take the concrete graph
$H_0-P-Z$. No selected pair there can obstruct $A$, since any
remaining such pair is bare. Thus the same proof with zero loss
gives drop $h$. Its total cost is
$$
 k+l+|P|+|Z|\le k+\Delta_w(C-d)<\Delta_h(C)
$$
whenever the original test was funded. No assumption about
monotonicity of Ramsey jumps enters. In particular, for bare
obstructions the full clearing is itself an allowed adaptive plan
with the enlarged common deletion and zero multiplicities on $A$.
Existence of a funded plan in this class is equivalent to existence
of a funded full clearing.

For a second automatic case, if *one fixed* list of at most $w$
exterior omissions always suffices, delete that list and $L$.
This costs at most $2w\le\Delta_w(C-d)$ by disjoint edges, even
with triangles. The substantive issue is dependence on $T$.

## 3. A triangle obstruction to the incremental step

Take $m\ge3$ labels $x_i$, indexed in increasing order. For each
$i$ add $u_i,v_i,z_i,t_i$. Join both $x_i,z_i$ to both $u_i,v_i$,
add $z_it_i$, and put in $u_i v_j$ exactly for $i\le j$.
The only triangles are the two on each diagonal $u_iv_i$.
The strict upper triangular edges are bare. No four-clique occurs.

Delete all labels. An answering selection can contain at most
one diagonal, since two contain a bare forward edge. One temporary
omission therefore suffices to restore **every label**. Each
diagonal can occur since $z_i$ still supports it. A permanent
clearing must hit each disjoint triple $\{u_i,v_i,z_i\}$,
otherwise the two endpoints alone are a safe answer obstructing
restoration. Exactly $m$ deletions are needed, even allowing tips.

This loss is attained at the top. On nonlabels there are at most
$m+1$ endpoints and at most $m$ points from the pendant pairs.
For any $i$, take all $u_j$ for $j\ge i$, all $v_j$ for $j\le i$
and all $t_j$. This works with any prescribed labels omitting
$x_i$. With all labels only $m$ endpoints are possible, attained
by all $u_j$. Thus even if permanent omissions merely have to
supply a common list for the original maximum answers, they must
hit every diagonal. An unrestricted deletion lowering rank can
behave differently.

## 4. Put the obstruction inside the packet comparison

Take $q=\lfloor\log m/\log\log m\rfloor$ for sufficiently large
$m$. Use the following extra components on nonlabels, with only
the indicated label contacts, as in [PacketRank §5](PacketRank.md).

* For each $i$ take $q+1$ disjoint four-vertex paths. Join their
  first points to $x_i$ and their last points to all other labels.
* For each $i$ take $q$ disjoint pentagons. Join position zero
  to $x_i$.
* Include a disjoint triangle-free Ramsey extremizer at cap $r$.

All new contacts are bare. With a prescribed label set $B$ taken
exactly, paths give two each except that for $|B|\ge2$ each path
indexed by $B$ loses one. Pentagons always give two. Including
the labels, the maximum is therefore
$$
 r+2m(2q+1)+2m+1+|B|
 -(q+1)|B|\,1_{|B|\ge2}-1_{B=J}.
$$
Hence $C=r+4m(q+1)+2$, every label lies in a maximum,
$\delta(B)=q|B|+1+1_{B=J}$ for $|B|\ge2$, and the maximizing
nonempty sets for $q|B|-\delta(B)$ are precisely singletons.
For a prescribed maximum through $x_1$, the other labels have
$2q+1$ disjoint private blockers apiece by taking first and third
path points and positions zero and two on their pentagons.
For $x_1$ itself take second and last on its paths and positions
one and three on its pentagons. The packet assertion concerns
the exterior labels $J-\{x_1\}$.

Apply §1 to $A=J$, $X=\varnothing$, $a=qm+2$, all $m_i=0$.
Delete both endpoints of every path and position zero of every
pentagon once. Then $P$ is empty, $w=1$, and
$$
 h=(q+1)m+2,\quad d=h-1,\quad k=3m(q+1),\quad
 c=C-d=r+3m(q+1)+1 .
$$
The output has rank exactly $c$ by §3 and the residual edges
and paths. Full clearing costs exactly $k+m$ for this deletion
and seed. Both bills are strictly funded for large $m$, since
$\Delta_d(C)\ge M(d)$ grows superlinearly and $k+m=O(d)$.
Thus **the total reduction works on this control**. What fails
is replacing the adaptive operation at no loss of funding margin.

## 5. Compare against the actual Ramsey jump

Fix a large constant $K$, put $s=m(q+1)$ and vary the integer
$r$ in $[Ks,2Ks]$. Use only the classical growth
$M(t)=\Theta(t^2/\log t)$ as in [PacketOwners](PacketOwners.md).
The mean of $\Delta_1(c)$ is $O_K(s/\log s)=o(m)$ by telescoping.
Also the mean of $M(C)-M(r)$ is at most
$(4s+2)M(\lceil2Ks\rceil+4s+2)/(Ks-O(1))$, by counting each jump
at most $4s+2$ times. Relative to $M(\lceil Ks\rceil)$ this is
$O(1/K)$ with an absolute constant for fixed $K$ and large $m$.
Choose one $r$ with both quantities at most three times their
respective means. Then
$$
 m>\Delta_1(c),\qquad n\ge M(r)\ge (1-O(1/K))M(C).
$$
The added module has order $O(s)$, and
$M(C)-M(r)\ge M(4s+2)$, so $n<M(C)$ for large $m$.
The packet scales $m=\Theta_K(C\log\log C/\log C)$ and
$q=\Theta_K(\log C/\log\log C)$ hold simultaneously. The ratio
$m/\Delta_1(c)$ even tends to infinity. This uses no conjecture
on individual jumps.

The control is disconnected and fails the actual first-failure
prices. It disproves an incremental inference from the packet
data and near-order alone. It does not disprove a total-budget
conversion, nor force a funded choice of seed and deletion in
a maximum-order failure. In particular the equivalence in §2
requires a uniform comparison on all safe selections. It does
not cover a decoder that only charges near-maxima or changes seeds.

[Checks](packet_clearing.py) verify the finite conversions and the
control identities. The asymptotic argument is on paper.
