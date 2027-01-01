# Combining reoptimized returns by moving the common part first

In [SeededHelpers](SeededHelpers.md) a tight return could require
restoring helper points absent from the chosen optimum. Charging
each such return to the seed can discard the entire list. Here the
restorations themselves become part of the switches. **No seed
budget is subtracted.** The compatibility test involves at most
three requests at once and permits overlapping changes.

The conclusion is a product with disjoint physical changes. It
works for arbitrarily many requests, even when the rank inequality
used to prove it is available only on two requests at a time.

## 1. Data and test

Work with the original forbidden bare edges and triangles in one
four-clique-free graph. Fix a safe helper $H$, a safe seed $W$,
and a largest $J\subseteq H-W$ safe with $W$. Write
$$
 r(V)=\max\{|D|:D\subseteq H-V,\ V\cup D\text{ safe}\}
$$
for safe $V$. Take disjoint nonempty requests $Y_i$ outside
$W\cup H$. Suppose each $W\cup Y_i$ is safe,
$$
 r(W\cup Y_i)=|J|-|Y_i|,\qquad
 r(W\cup Y_i\cup Y_j)\le |J|-|Y_i|-|Y_j|                         \tag{1}
$$
for distinct indices when the argument is safe. These conditions
apply to reoptimized tight requests of size at most $b/2$ outside
the helper in [SeededHelpers (2)](SeededHelpers.md#1-finite-statement).
No condition is imposed on the price of larger unions.

Choose **one actual optimum per request** after insertion. Write it
as $(J-L_i)\cup K_i$, where $L_i\subseteq J$ and
$K_i\subseteq H-(J\cup W)$. Thus $|L_i|=|Y_i|+|K_i|$. Use a subscript
$I$ on $L,K,Y$ for the respective unions over an index set $I$.
Test safety of
$$
           W\cup (J-L_I)\cup K_I\cup Y_I                         \tag{2}
$$
for all pairs and triples of indices. Only frozen conflicts count.
The choices cannot be changed from test to test.

**Product theorem.** If the tests pass, (2) is safe and has order
$|W|+|J|$ for every $I$. Furthermore one can first exchange all
multiply restored points into the base at zero cost in order.
From this new optimum, disjoint switches independently realize
every requested subfamily, with the same order. A private
restoration may still be required as part of a switch.

## 2. Why restored points pay for themselves

Safety of (2) for all $I$ follows immediately. If a conflict
survives, choose one index supplying each of its points outside
$W\cup J$. At most three indices suffice, and taking fewer indices
only restores more of $J$.

Let $K$ be the union of all $K_i$. On $K,J$ draw $uv$ if
$u\in K,v\in J$ and $u,v$ form a triangle with a point of $W$.
For $A\subseteq K$, the set
$$
                     W\cup A\cup(J-N(A))
$$
is safe. Indeed $W\cup K$ is safe by the full union, $W\cup J$
is safe, and $K\cup J\subseteq H$ is safe. A remaining conflict
must use all three parts. Optimality of $J$ gives $|N(A)|\ge |A|$.
Fix one Hall injection $\mu:K\to J$. It satisfies
$\mu(K_i)\subseteq N(K_i)\subseteq L_i$ for every $i$.

For each pair, safety and (1) give
$$
 |L_i\cap L_j|\le |K_i\cap K_j|.
$$
But the left intersection contains $\mu(K_i\cap K_j)$. Consequently
$$
                 L_i\cap L_j=\mu(K_i\cap K_j).                    \tag{3}
$$
In particular $L_i-\mu(K_i)$ consists of $|Y_i|$ points private
to $i$, and is disjoint from the entire image of $\mu$. For every
$I$ this proves $|L_I|=|Y_I|+|K_I|$. No higher-order rank bound
or independent choice of matchings has been used.

## 3. A single new base with disjoint switches

Let $K_*$ consist of points occurring in at least two $K_i$, and
$L_*=\mu(K_*)$. Every neighbour of a multiply restored point lies
in the corresponding pair intersection in (3), so $N(K_*)=L_*$.
Install
$$
                    J_*=(J-L_*)\cup K_* .
$$
It is optimal with $W$ by §2. At index $i$ replace
$L_i-L_*$ by $Y_i\cup(K_i-K_*)$. These changes have equal sizes
on both sides and are pairwise disjoint by (3).

To check safety for any chosen indices $I$, the resulting row is
$$
       W\cup(J-(L_*\cup L_I))\cup K_*\cup K_I\cup Y_I .
$$
A new conflict compared with (2) uses $u\in K_*-K_I$. If it
uses no surviving old point of $J$, it occurs in the full union
(2). If it uses no request point, a conflict involving a surviving
$v\in J$ must be a triangle with $W$, impossible since $v$ would
be in $N(K_*)$. The remaining case is a triangle $uvy$ with
$y\in Y_i$, $i\in I$. For two distinct suppliers $p,q$ of $u$,
the tests on $\{i,p\},\{i,q\}$ force $v\in L_p\cap L_q$ since
$v\notin L_i$. This puts $v$ in $L_*$ by (3), a contradiction.

Thus $m$ compatible requests give $2^m$ distinct rows. Requests
are outside the helper, so their presence identifies the choices.

## 4. What can prevent a large product

For any fixed list of optima, let $e$ count failing pairs and $t$
failing triples containing no failing pair. Each failure has an
actual witness in (2). A minimal failing triple needs three
inserted points forming a triangle, each supplied by just one of
its three indices within that triple. Otherwise two suppliers
suffice. A minimal failing pair needs an inserted point exclusive
to each side within that pair. A third point can lie in $W$ or
the surviving $J$, or itself be inserted.

Retain indices independently with probability $p$ and remove
one participant from each surviving failure. The theorem gives
a product on at least
$$
                       mp-ep^2-tp^3                              \tag{4}
$$
indices for some outcome. In particular if the largest compatible
product on this list has size $s$ with $1\le s\le m/2$, taking
$p=2s/m$ gives $e+2st/m\ge m^2/(4s)$. This applies to every
fixed choice of optima. It counts actual failed unions, even
when the graph joining all shared helper contacts is complete.

The triple test is necessary in general. Use a triangle on three
requests, each with a private bare edge into an independent
three-point helper and take the empty seed. The singletons and
pairs are tight, all pairs pass, and the three requests are unsafe.

### A concentration alternative at Ramsey order

For the cutoffs of [SeededHelpers §4](SeededHelpers.md#4-application-with-the-same-diamond-tests),
put $B=1+ba(1+A)$ and $g=|H-W|-|J|$. Here $g\le abf_i$.
Take $m$ disjoint reoptimized tight requests outside $H$, each of
size at most $b/2$. Let $w$ be the largest number of chosen
restorations using any one point of $H-(W\cup J)$, or zero if
none. There is also a product of size at least
$$
                      \lceil (m-wg)/B\rceil .                    \tag{5}
$$
Indeed discard requests with nonempty restorations **before**
separating, at a cost of at most $wg$. In the rest join requests
connected by a drawn edge or sharing a drawn neighbour in $J$.
The maximum degree is at most $B-1$. An independent family passes
all tests by [SeededHelpers §3](SeededHelpers.md#3-joint-assignments-and-simultaneous-returns).
This places the subtraction inside the numerator when use is
dispersed. For example when $m=\Omega(C/\log\log C)$ and
$w\le C^{50\lambda}$, we have $wg=O(C^{1-6\lambda})=o(m)$,
giving $\Omega(m/C^{141\lambda})$ switches. This is conditional
on a tight list of that size.

Conversely if fewer than $m/(2B)$ switches are possible, more
than half the requests require restorations (take empty ones
whenever possible). Some point must be used more than $m/(2g)$
times, with $g=0$ impossible. This is a constraint on every
choice of optima. If $J$ is unique, every two requests restoring
that point fail the pair test. Indeed for a passing pair the
two-index version of §3 would give a different optimum. Without
uniqueness, a shared restoration can instead enable the common
move, as follows.

## 5. An unbounded family with no individual fixed-completion switches

Use $m\ge 2$ requests $x_i$, one seed point $s$ and helper
$$
                H=\{p,u\}\cup\bigcup_i\{p_i,q_i,u_i\}.
$$
Put triangles $spu,sp_i u_i,sq_i u_i$, and join $x_i$ to
$p,p_i,q_i$. There are no other edges on these vertices.
The requests and $s$ are one independent source. The helper is
safe, the listed triangles are exhaustive and the request contacts
are bare.

With $W=\{s\}$ an optimum uses either $p$ or $u$, and both
$p_i,q_i$ at every index. Any $x_i$ therefore costs at least two
in **every** fixed optimum. Reoptimization on any subfamily costs
exactly one per request. Use $u$ and switch each affected
$p_i,q_i$ to $u_i$. Starting with $p$, all nonempty individual
changes restore $u$ and lose $p$. All tests pass, so the common
move is precisely $p$ to $u$, followed by the independent changes
$\{p_i,q_i\}$ to $\{x_i,u_i\}$. Even after that common move, none
of the private restorations can be dropped.

This can occur after a legal seed step in the finite comparison.
Add one extra isolated label outside both sources. Give each
vertex so far a private mate in an independent recipient $R$.
Also join $s$ to the mates of all $x_i$ and of the extra label.
The matching remains bare and proves that $R$ is maximum.
The helper loses $m+1$ upon inserting $s$, but $s$ costs $m+2$
recipient points. With empty initial exclusions and degree cutoff
at least $|H|$, this is a valid step. Its closed drawn neighbourhood
misses all $x_i$. The remaining requests each cost at most one
on the residual recipient by their private mates, so the helper
can stop. This control has linear order in the cap. It does not
model a first failure.

At Ramsey order, the seeded inequality supplies the pair bound
for each helper outside the requested sources. The outstanding
obstruction is a shortage of reoptimized tight requests or a
large family of actual incompatible pairs and triples across every
choice of their optima. The physical record packing alone has
not been shown to exclude either possibility. Equal-order rows
do not yet produce an order gain.

[Checks](restored_switches.py) exercise both product constructions,
the matching, minimal failures and the controls.
