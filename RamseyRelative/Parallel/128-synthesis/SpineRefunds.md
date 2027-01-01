# Paying for a common support deletion with crossing pairs

Work at the least failing cap $C$, in **one** graph $G$ of maximum order
$n=L(C)>M(C)$ and then minimum marked-edge count, as in
[DistanceRecovery](DistanceRecovery.md). Here $M(c)=R(3,c+1)-1$.
A safe selection avoids bare edges and triangles. The graph is $K_4$-free.
Every neighbourhood is safe, so degrees are at most $C$.

There are two short dependencies. [ProtectedPayment, Section 5](ProtectedPayment.md)
supplies the partition under small net payment. The greedy proof of
[ContactBudget, Section 4](ContactBudget.md) prices the remaining conflicts.
The conversion between them is a graph construction. It does not assume
that a positive payment already wins, or use any of the later exchange machinery.

## 1. Which contacts can carry the bill?

Take the maximum and two successive banks there. Suppose every disjoint
safe $V,E$ and $Y\subseteq V$ satisfy
$c_E(Y)\le |Y|+d_V+d_E+\lfloor C^{1-\epsilon}\rfloor$
for fixed $0<\epsilon<1/2$, where $d_F=C-|F|$ and $c_E$ counts minimum
omissions to admit the entrants. Outside the banks we have $U$ of size
$N=n-o(n)$, every point tipping a nominated spine between the first two
banks. Assign **any one** such spine to each point. There are at most $2C$
classes. Each is independent since two adjacent tips would give a four-clique.

A bare edge in $U$ has disjoint assigned spines. Every triangle in $U$
has an edge with disjoint assigned spines too. Otherwise its three spines
are pairwise intersecting in a bipartite graph, hence share an endpoint.
That endpoint completes a four-clique.

Let $E$ pick one edge per original conflict in $U$, with repetitions
collapsed. We may require disjoint spines or relax that requirement at
will. Every edge crosses classes. For $D\subseteq U$,
$$
 |E[U-D]|\ \ge\ B(N-|D|),\qquad
 B(t)=\sum_{q\ge0}(t-C-qC)_+ .                                      \tag{1}
$$
Here edge bars count edges. Order the classes and orient forward. Remove
the points with forward degree above $q$ in the remainder. In order, take
every available point of each class and discard its forward neighbours.
The chosen set is originally safe, so at most $C$ were taken and at most
$qC$ discarded. Summing the high-degree counts proves (1). In fact the
same proof works with singleton classes on any original region.
Independence gives the bill $N-C$ directly. The extra content of the
nominations is the separation of the two spines, not the density alone.

## 2. A simultaneous refund in the actual graph

Delete any $Z$ and take disjoint pairs $e_i=x_i y_i$ outside $Z$,
$i=1,\ldots,p$. Each is originally marked and **all** its tips are in $Z$.
Put $P=\bigcup e_i$ (identifying an edge with its endpoints), and
$O=V(G)-(Z\cup P)$. Select a row $R_i\subseteq O$ for each pair.

* Each row is originally safe. Write $I_i$ for the isolates of $G[R_i]$.
* For $a\in e_i$, each original bare neighbour in $O$ belongs to $I_i$.
  For each original triangle $auv$ with $u,v\in O$, either its outside
  pair belongs to $G[R_i]$ as an edge or it meets $I_i$.
* Require $P$ originally safe and every triangle outside $Z$ using
  points of two different pairs to have its third point in $O$ and
  in **both** corresponding isolate sets. Either site may be selected
  alone, so this tests both rows.

Install $p$ independent new vertices, site $i$ joined precisely to $R_i$
in $G-Z$. No four-clique appears since each row is triangle-free. No
original bare edge gains a tip since each row avoids such edges.
Each matched edge remains bare since the rows miss $P$.

For any output safe selection remove its selected sites. For each such
site insert **one missing endpoint of its own pair**. There is always one.
The old selected vertices were originally safe. An original conflict with
one inserted point and the others in $O$ was prevented by the row, since
site contacts to isolates are bare and a row edge makes a triangle with
the site. A conflict inside $P$ is impossible. A triangle with two points
in $P$ was excluded by an isolate at the site of the inserted point.
This gives the original cap for the entire output.

Consequently $p>|Z|$ wins by order. At equality it also wins if
$$
               \sum_i |R_i-I_i| < m_G(Z),                           \tag{2}
$$
where $m_G(Z)$ counts original marked edges incident to $Z$, once each.
Only site edges to nonisolates can add marks, since any row edge was
already marked in $G$. This second test uses the tie-break at maximum
order. In particular one independent row for a pair with a unique tip
already gives strict descent. All these comparisons permit mark losses
on further edges without taking credit for them.

## 3. What simultaneous failure costs

For each $z\in U$, consider edges $xy$ in its link on $U$ with **unique
tip in the entire graph** equal to $z$. Restrict to disjoint assigned
spines at $x,y$. Call the edge usable if the first two row tests in
Section 2 work for that single pair and $Z=\{z\}$. It suffices to try
rows inside $(N(x)\cup N(y))-\{x,y,z\}$, since restriction to this set
preserves all required blockers. The entire displayed row works if
originally safe and all original bare neighbours of the pair in it are
isolated there. Failure of that particular row alone does not prove
unusability.

Let $r_z$ be the maximum matching size among usable pairs. For **any**
such matching, every two of its edges have a connecting edge with a
second tip outside $N[z]$. Indeed otherwise take just these two pairs.
Their endpoints form an originally safe set in $N(z)$. There is no
triangle using both pairs and surviving deletion of $z$. Remove the other
pair's endpoints from each single row. This retains the single-owner
tests on $O$, and the simple compatibility test is vacuous. The two
sites beat the one deletion. A second tip of a connecting edge must lie
outside $N[z]$ by four-clique exclusion. More precisely, the two rows
after restriction must fail the common isolate test for some such tip,
for every choice of single rows.

Let $b_z$ count the edges in $G[N(z)\cap U]$ with an additional tip
anywhere in the graph. Different unordered pairs of matching edges use
different connecting edges. Thus
$$
                          \binom{r_z}{2}\le b_z .                    \tag{3}
$$
No matching or row at another $z$ has to be installed with this one.

## 4. A global alternative

Count distinct bare edges of $U$ and distinct edges in $U$ with disjoint
assigned spines having at least two original tips. Add the number of
distinct disjoint-spine edges with unique tip in $U$ failing the single
row test. Call the sum $F$. Then
$$
 B(N)\ \le\ F+2\sum_{z\in U}r_z
        \ \le\ F+2N+2\sqrt{2N\sum_{z\in U} b_z}.                    \tag{4}
$$
Indeed use a counted edge wherever possible. Every remaining triangle has
a usable disjoint-spine edge $xy$ opposite some $z$. The endpoints of a
maximum matching at $z$ cover all usable edges there. Project the triangle
onto the spoke from $z$ to a covering endpoint. These emergency spokes
still cross classes, though they need not have disjoint spines. Now apply
(1), (3) and Cauchy–Schwarz. The proof repeats on any subset of $U$ with
the original tips and single-row tests frozen.

Thus either $\Omega(n^2/C)$ distinct contacts already occur in $F$, or
there are $\Omega(n^3/C^2)$ incidences of a triangle inside $U$ with a
multiply supported side. In the latter case these incidences include
the connecting edges from (3) with external second tips, by using only
one chosen connector per pair in that bound. In particular if all edges
inside $U$ have at most one original tip, at most $2N$ emergency spokes
are needed. With no bare edges either, the full quadratic bill up to
$2N$ must come from failed single rows.

The two outcomes can overlap. Neither the nomination theorem nor the
partition price supplies an upper bound on $F$ or the connector count.
In particular a dense originally bare exterior cannot furnish a single
support refund by this construction. The unresolved conversion is to
pay for supports across these remaining contacts, or bypass them. The
large-payment branch is separate and still open.

## 5. Controls

For arbitrary $p\ge2$ use triangles $zx_i y_i$ with all other points
distinct. Add a pendant bare edge $zt$. Give each endpoint its own private triangle on two fresh
points, serving as its assigned spine. Deleting $z$ makes every pair
bare. Use both private spines as the row for each pair. This wins $p-1$
vertices. In fact the original cap is $4p+1$ by taking all spine points and $t$,
bounding each private triangle by two and the pendant edge by one, and deletion of $z$ alone
does not lower it. The controls model the assignment geometry, without
claiming the bank or order hypotheses.

For the obstruction take triangles $zxy,zuv,zxu,xuw$ and no further
edges. The private pairs $xy,uv$ have individual rows $\{u,w\}$ and
$\{x,w\}$. After removing the other pair from each row the singleton
$\{w\}$ would actually satisfy both isolate tests. To see the danger
of keeping the original rows unchanged, they allow $y,v,w$ together
with both sites, exceeding the original cap four. The second tip
alone is necessary for interference but need not prevent a better
choice of rows.

[Finite checks](spine_refunds.py) test the construction and the
simultaneous obstruction. These are paper results, with no change to
the certified numerical threshold.
