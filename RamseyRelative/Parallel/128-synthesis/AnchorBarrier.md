# How many labels can share a Ramsey template?

There is a square-root threshold for [shared anchors](PacketAnchors.md)
on a family with growing packet size and growing joint deficits.
It holds over **all exterior deletions**. At one end even arbitrary
wiring of the auxiliary sites cannot give strict order gain. At the
other end the actual anchor graph works, even with every label
represented. The number of copies per anchor matters.

This separates a packet argument from a first-failure argument.
These connected examples approach Ramsey order in ratio from below.
A specific smaller-cap deletion excludes them at first failure.
The examples do not settle the existence question there.

## 1. Statement and a test on one graph

Write $M(j)$ for maximum triangle-free order at independence cap
$j$, with $M(0)=0$. Safety excludes bare edges and triangles.
Let $P$ be an independent packet of $m$ labels in a graph of safe
rank $C$. Pay once for $P$ and for a set $Y$ outside it, $w=|Y|$.
Keep the induced exterior. Install

* $p$ mutually independent representatives, each seeing a subset
  of its label's surviving exterior neighbours, with any multiplicities,
* $f$ other sites with no contacts to the exterior, with arbitrary
  edges among them and to the representatives.

Require four-clique freedom and safe rank at most $C$. For a real
load parameter $\rho\ge1$ impose only
$$
                         f\le M(\lfloor p/\rho\rfloor).             \tag{1}
$$
This includes the shared template with $a$ anchors, $h$ labels per
anchor, $p=ha$ and $f=M(a)-a$ for $\rho=h$. It also includes plain
copies with any multiplicities. A gain means $p+f>m+w$.

**Theorem.** Take integers $z$ tending to infinity, $m=z^4$, $q=z^2$,
$b=m(q+1)$. There are connected triangle-free graphs with
$n/M(C)\to1$ from below and a packet $P$ as above. Every label
occurs in a maximum. Every safe set with $l\ge2$ labels loses at
least $ql$ ranks. There are absolute constants $0<c<D$ such that

1. For $\rho\ge D\sqrt b$ no installation satisfying (1) gains,
   for **any** $Y$. In particular this defeats full sharing
   ($h=m$) even if the rows are thinned or the template is redesigned.
2. For $\rho\le c\sqrt b$ a single deletion and one shared
   template gain with at least $\rho$ labels per anchor and every
   label used. One may instead use a fixed subset of labels uniformly.
   The same deletion already pays directly at smaller cap.

Here is the underlying test, also valid outside the examples.
For $J\subseteq P$ let $r(J)$ be the intrinsic safe rank of the
surviving exterior after removing all neighbours of $J$. Then
$$
       \sum_{x\in J}p_x\le C-r(J),\qquad f>0\ \Longrightarrow\
       r(\varnothing)<C .                                         \tag{2}
$$
Indeed an intrinsic selection stays safe in the larger host and
can take all the indicated representatives, or one exterior-free
site in the second test. Thus even different singleton optima bound
one common vector of multiplicities. The proof below uses both
singletons and the whole packet. For a target $C-t$ replace $C$
in (2) by $C-t$. The negative result concerns strict order gain,
not the smaller-cap price or a tie-break on edges.

## 2. A packet with robust exterior

Use [Ramsey growth](RankLoss.md) $M(k)=\Theta(k^2/\log(2k))$ for
$k\ge1$. Put $N=z^{20}$ and $L=\lfloor\eta N/\log N\rfloor$ for
a sufficiently small fixed $\eta>0$. Choose a triangle-free graph
$B$ maximizing $|B|-L\alpha(B)$ at rank at most $N$. Write
$s=\alpha(B)$. As in [MinimumRecall §3](MinimumRecall.md),
$$
       |B|=M(s),\qquad s-\alpha(B-X)\le |X|/L .                    \tag{3}
$$
Indeed compare with each induced deletion. The objective is
$\Omega(N^2/\log N)$ by testing rank $N$, so $s=\Theta(N)$ by
the upper growth bound. Positive-cap [gluing](AdjacentClasses.md)
gives connectivity. Every root belongs to a maximum by independent
twinning, and its degree is at most $s$.

Use $b$ disjoint pieces with a designated root in each underlying
copy of $B$. Each label owns

* one private copy with the root removed, the label joined to the
  former neighbours of that root,
* $q$ intact copies, the owner joined to the root's neighbours
  and **every other label** joined just to the root in each.

Add an independent packet of labels with exactly those contacts.
Put $K=bs$. Take a further graph $H$ of rank $R$, order $M(R)$,
satisfying (3) with slope at least $2L$, by the same optimization
with a sufficiently large cutoff. Join a point $v_0$ of $H$ by
one bridge to a nonlabel vertex of an intact piece. The graph is
connected and triangle-free. In lower bounds always avoid $v_0$.

The exterior alone has rank $C=K+R$ by (3). One selected label
costs one in its private copy, exactly by restoring the root.
Its intact pieces can use maxima through their roots. Other intact
pieces can avoid their roots at no loss. Thus every singleton
attains $C$. With $l\ge2$ labels each selected owner's intact pieces
must avoid both root and neighbours, costing at least one each by
root insertion. The private losses pay for the labels, proving the
claimed joint deficit.

The order is $M(R)+bM(s)$ since private roots balance the labels.
Gluing gives $M(K)\ge bM(s)+b-1$, hence strict shortfall. Choose
$R$ arbitrarily large after fixing $z$. The bound
$M(i)-M(i-1)\le i+1$ follows by deleting a closed neighbourhood.
Thus $M(R+K)-M(R)\le K(R+K+1)=o(M(R))$ with suitable choices.

## 3. One upper bound over all cuts

Write $u,v$ for deletions in the pieces and in $H$, $w=u+v$.
If $w<L/2$, (3) still gives full exterior rank even avoiding
$v_0$, so $f=0$. For label $x$, let $u_x$ count deletions in its
own pieces. In all other pieces avoid the root at no rank cost,
including pieces with the root already absent. In its own pieces
restrict the original singleton completion, losing at most $u_x$.
By (2), $p_x\le1+u_x$. Summation gives $p\le m+u$.

Suppose $w\ge L/2$. Write $e$ for the rank loss in $H$ after its
deletions and avoidance of $v_0$. Then
$$
            e\le(v+1)/(2L),\qquad M(e)\le v+1,                    \tag{4}
$$
the latter by comparing the surviving order with $M(R-e)$ and
using superadditivity. In each piece avoid the entire closed root
neighbourhood, counting a missing private root inside this charge.
This clears **all** label contacts at once. By (2) and (3),
$$
 p\le e+t,\qquad t=\min\{K,A+u/L\},\qquad A=b(s+1)/L .
$$
Uniformly in the deletion, $p=o(w)$ since $A=O(b\log N)=o(L)$.
Also
$$
      t^2/w\le 4A^2/L+2K/L=O(b\log N).
$$
Indeed $t\le A+\min(K,u/L)$ and the squared minimum is at most
$Ku/L$.

If $e>t$, put $i=\lfloor 2e/\rho\rfloor$. Superadditivity gives
$\lfloor\rho/2\rfloor M(i)\le M(e)$, so $f=o(w)$ by (4).
Otherwise put $i=\lfloor2t/\rho\rfloor$. For $i<N^{1/4}$,
$f\le M(i)=O(\sqrt N)=o(w)$. For larger $i$ the logarithm in
Ramsey growth gives
$$
                  f\le M(i)=O(t^2/(\rho^2\log N))
                            =O(bw/\rho^2).
$$
Choosing $D$ sufficiently large makes $p+f<w$ for large $z$.
This argument even allows mixed rows supported anywhere in
$N(P)$ in the large-deletion case.

## 4. A funded installation and the first-failure screen

Delete $P$ and $j=\lfloor b/2\rfloor$ intact pieces away from the
bridge. The common bill is $m+jM(s)$. The remaining rank is at
most $C-js$. Set
$$
             a=\lceil F\sqrt b\,s\rceil,\qquad
             h=\lfloor js/(2a)\rfloor .
$$
For a sufficiently large absolute constant $F$ the two Ramsey
growth bounds give $M(a)>2jM(s)$ since $\log a=O(\log s)$.
Here $h=\Theta(\sqrt b)<m$ and $a>m$ eventually.

In a triangle-free extremizer of order $M(a)$ replace each of
$a$ independent anchors by $h$ independent representatives with
the anchor's template neighbours. Assign $h$ distinct labels per
anchor cyclically across the packet, keeping their surviving
contacts. All labels occur. The output is triangle-free since
each representative sees independent neighbours on each side
and the two sides have no mutual edges. Any selection takes at
most $ha$ representatives and at most $a$ other new sites, so
its size is at most $C-js+ha+a\le C$. The installed order
$ha+M(a)-a$ exceeds the whole bill. This gives (1) for
$\rho\le h$. Using the same $h$ labels at every anchor works too.

Finally the **unreconstructed** deletion already satisfies
$$
         m+jM(s)<jM(s)+j-1\le M(js)\le M(C)-M(C-js).
$$
Thus this particular concentration in separate pieces is impossible
in a first failure. The construction isolates the missing input.
Even growing simultaneous deficits, singleton attainment and
asymptotically full order do not force an affordable full-sharing
installation. A proof using those installations at first failure
must exploit additional structure such as the exclusion of the
direct deletion above. No failure of arbitrary partial sharing in
a first failure follows.

[Checks](anchor_barrier.py) exercise the graph and accounting.
The asymptotic bounds are paper arguments.
