# Controlling spare-tip reuse across a bank of linear total order

Fix $0<\epsilon<1/4$. In one four-clique-free graph $G$ of
safe rank $C$ at the least failure, $n>M(C)$, there exist
$$
             q=\Theta_\epsilon(n/C)
$$
disjoint originally safe selections of sizes at least
$(1-\epsilon)C$. For all but $O_\epsilon(q\log C)$ unordered
pairs of selections we can simultaneously choose a record.

* It is an originally bare crossing edge, or a crossing
  triangle with two vertices in one selection and the third
  in the other. In the triangle case the repeated side's
  internal edge has an assigned second tip **outside the
  entire bank**. The four points induce a diamond.
* Each physical vertex is in only $O_\epsilon(1)$ chosen
  records, counting all roles. Thus a constant number of
  classes suffice to make records vertex-disjoint within
  each class. One class supplies $\Omega_\epsilon(q^2)$
  completely disjoint records on distinct pairs.

In fact there is a subfamily of $\Omega_\epsilon(\sqrt{n/C})$
members with **every pair represented and all records mutually
vertex-disjoint**, including the external tips.

This trades the protection of **all** internal edges in
[ExternalBank](ExternalBank.md) for control of the crossings.
Here the bank occupies a positive fraction of the original
order. Only the designated spines are guaranteed external
tips. No independence preprint is used.

## 1. Pay for the loss of second tips before taking selections

Write $d=\lfloor\epsilon C/4\rfloor$, $B=n-M(C-d-1)$ and
$s=C-d$. Safety forbids triangles and bare edges, the latter
meaning edges with no common neighbour (tip) in the host.
By disjoint union $B\ge M(d+1)+1=\Omega_\epsilon(n)$, using
[classical Ramsey growth](RankLoss.md) and the usual
$n\le M(C-1)+C+1$. A deletion of less than $B$ leaving
intrinsic rank below $s$ gives a smaller-cap contradiction.

Choose a small fixed $\eta>0$ with $6\eta n<B$.
In a host $H$ count edges with at least two tips by $e_2(H)$.
While a set $U$ satisfies
$$
             e_2(H)-e_2(H-U)>K C |U|,\qquad K=1/\eta ,
$$
delete it, starting at $G$. This costs at most $\eta n$
vertices in total since $\Delta(G)\le C$ by neighbourhood
safety. This is the support term of [SupportPrice](SupportPrice.md).
In the final $H$, for every $U$, at most $KC|U|$ twice-supported
edges of $H$ have at most one tip left outside $U$, including
edges that also lose an endpoint.

We need a **single** probe $Q$ of size at most $2\eta n$ such
that each intrinsic safe selection of size $s$ in $H-Q$ has
at most $b=\lceil 2(C+1)\log(n+1)/\eta\rceil$ different
vertices occurring as sole tips in $H$ of its internal edges.
Sample each point of $H$ with probability $\eta$. Any fixed
set with more than $b$ such tips survives intrinsically with
probability at most $\exp(-\eta b)$ since every such tip must
be missed. Union bound over at most $(n+1)^C$ sets and Markov
on probe size prove existence.

For a sufficiently small constant $\alpha>0$ choose
$m=\lfloor\alpha n/C\rfloor$, with $\alpha\le\eta$.
Greedily take $m$ disjoint intrinsic $s$-sets $T_i$ in $H-Q$
by deleting the earlier members. At each choice the total
physical deletion is less than $B$. All chosen sets remain
intrinsically safe in $H-Q$ on restoring earlier members.
Restore $Q$ too for the rest of the proof. The original
cap will be used for comparisons, while all spare tips will
come from $H$.

## 2. Almost every pair has a linear list

For each pair of members take a maximal vertex-disjoint
family of original forbidden cliques in their union. Each
clique crosses. Their vertices meet every conflict, so there
are at least $(2s-C)/3$ cliques. Retain exactly
$r=\lfloor C/5\rfloor$ of them.

Discard a triangle if its internal edge has no second tip
in $H$. For each repeated side $T_i$, across **all** partner
members, at most $b$ triangles are discarded. Their opposite
vertices are sole tips in the probe list for $T_i$, distinct
within a comparison by disjointness and across comparisons
by disjointness of the bank. Ignore pairs losing more than
$r/2$ cliques. There are at most $2mb/r=O_\epsilon(m\log C)$
such pairs. Each remaining list has length between $r/2$ and
$r$. Different lists may share vertices and even spines.

## 3. Assign spare tips to every listed triangle

A triangle with internal edge $e$ and opposite point $z$
requests any tip of $e$ in $H$ other than $z$. We can arrange that each point serves at most
$$
                        D=\lceil KC\rceil+m
$$
requests in a simultaneous assignment.

To prove existence fix any set $U$ of potential servers.
Count requests all of whose options are in $U$.

* If $z\in U$, charge $z$. A vertex occurs in at most
  $m-1$ comparison lists and at most once per list.
* Otherwise $e$ has exactly one tip outside $U$, namely $z$.
  It loses its second support on deleting $U$. The spine
  identifies this request uniquely among the requests in
  this case. Indeed the spine determines the repeated member,
  its sole remaining tip determines the other member, and
  the list for that pair uses the spine at most once.

Thus the count is at most $D|U|$. Hall's theorem with $D$
copies per server applies, by taking $U$ to be the union of
the options of any proposed subfamily. This handles repeated
spines without paying for the same support loss more than
once. The assigned point need not yet be external to the bank.

## 4. Separate the roles without losing a linear list

We now move some bank vertices to the exterior. Write
$p=\epsilon/32$ and take a sufficiently large constant $A$
depending on $p$. For each list mark every assigned spare
used there more than $h=C/(A\log C)$ times. Put all marked
points outside the bank permanently. This moves at most
$m^2 A\log C$ points, since each list has length at most $C$.
By taking $\alpha$ sufficiently small after $A$, this is at
most $pmC/4$, using $n=O(C^2/\log C)$. Drop any member losing
more than $pC$ points. At least $3m/4$ members remain.
Discard incident lists of dropped members and all cliques
meeting a moved point, testing only the original two or three
clique vertices. Each surviving list still has at least
$r/2-2pC\ge C/16$ entries for sufficiently large $C$.

Move each remaining bank vertex outside independently with
probability $p$. Keep an entry if its clique stays inside
and, for a triangle, its assigned spare is outside. Its
probability of retention is at least $p(1-p)^3$. Put
$u=p(1-p)^3/16$. Each list expects at least $uC$ successes.

Here is the concentration calculation, since assuming independent
entries would lose the point of the assignment. In one list
changing a bit affects at most $a_v$ entries, where $a_v$ is
the number using that vertex in any role. For the random bits
only, $a_v\le 1+h$ and $\sum a_v\le4C$. The probability of
fewer than $uC/2$ successes is at most
$$
       \exp\left(-2(uC/2)^2/\sum a_v^2\right)
       \ \le\ \exp\left(-u^2 C/(8(1+h))\right).
$$
Indeed expose bits successively and take conditional expectations.
The centred increments have conditional range of length at most
$a_v$. Their log moment generating functions at $t$ are bounded
by $t^2 a_v^2/8$, by integrating the tilted variance bound
$a_v^2/4$ twice from zero. Multiply the conditional bounds and
optimize the exponential tail estimate. A constant list needs
no tail bound. Choose $A$ so the failure probability is below
$C^{-4}$ for large $C$. The same argument bounds the probability
of more than $2pC$ further losses in one member by
$\exp(-2p^2 C)$. A union bound gives a common outcome with
all required properties. Each surviving member has order
at least $C-d-3pC\ge(1-\epsilon)C$.

## 5. One physical choice per pair

Take a uniform fractional choice from each remaining list,
including the assigned spare in the record. A physical point
has total load at most
$$
                   L=2(m+D)/(uC)=O_\epsilon(1),
$$
since initially it occurred in at most $m$ cliques and was
assigned at most $D$ times. Round with the
[bounded incidence argument](CommonTipCost.md#4-two-actual-obstructions-per-vertex-simultaneously).
For completeness, maintain all list sums and resource loads
as equalities. Fix integral coordinates permanently. Drop
a resource equality when it touches at most eight fractional
entries. With $f>0$ fractional variables the number of
nontrivial list rows is at most $f/2$ and the number of
remaining resource rows is at most $4f/9$. Move along a
nonzero null direction to a box endpoint. The process finishes
with exactly one entry per list and load at most $L+8$.
A dropped row can gain at most eight. Greedy colouring of
record intersections takes at most $1+4\lceil L+8\rceil$
colours. This proves the claim with $q$ the surviving number
of members.

### A common deletion in the original graph

In any one disjoint class every chosen triangle record has
its full diamond intact before deletion. The assigned exterior
tips are all distinct. After any $w$ physical deletions at most
$w$ records in that class are damaged, regardless of the role
of the lost vertex. Across the whole choice at most $(L+8)w$
records are damaged. In particular after $o(n/\log C)$
arbitrary deletions all but $o(q^2)$ pairs still have their
chosen physical evidence, since $q^2=\Theta_\epsilon(n/\log C)$.
This statement concerns the records. The entire trimmed members
need not be intrinsically safe after deletion of their supports.

## 6. No missing pairs and no shared witnesses in a subfamily

The extraction tolerates an arbitrary common deletion of
$w=o(q^2)$ points after the physical records have been fixed.
Remove from consideration any member losing more than
$\epsilon C/2$ vertices. This costs at most $2w/(\epsilon C)=o(q)$
indices. The remaining index set has size $N\ge q/2$. Call
unrepresented or damaged pairs bad. Their number is at most
$$
                  F=2mb/r+(L+8)w .
$$
For each two distinct records with a shared vertex, forbid the
union of their index pairs. Such unions have at least three
indices and at most four. Their number with repetitions is at
most $J=4\lceil L+8\rceil q^2$, by the load bound.

Sample indices independently at rate
$$
   z=\min\left(1,\ \frac{N}{4(F+1)},\
                       \sqrt{\frac{N}{4(J+1)}}\right).
$$
Discard one index per sampled bad pair and per sampled forbidden
union. The expected number left is at least
$Nz-Fz^2-Jz^3\ge Nz/2$. Thus the number of surviving selections
with all pairs served by mutually disjoint intact records is
$$
     \Omega_\epsilon\!\left(\min\{\sqrt q,\ q^2/(w+1)\}\right).
$$
Here $q/\log C\gg\sqrt q$. In particular the square-root size
persists through $O(q^{3/2})$ arbitrary deletions. Conditional
expectations on the displayed finite list suffice to select the
indices. The surviving subsets are safe in the original graph,
with all designated spines still supported in the damaged host.
Extra edges between distinct records are allowed.

The obstruction now requires a simultaneous choice on nearly
every pair at constant physical load. The proof does not force
triangles rather than bare edges. Even a large disjoint class
of diamonds does not show that deleting its tips decreases
global rank, since other tips and other selections may survive.
The missing step is a cap-preserving recovery using the shared
selections, or an affordable deletion defeating all alternatives.

[Checks](bank_loads.py) test the sole-tip count, the two Hall
charges, the separation of heavy spares, rounding and the
subfamily extraction on local inputs.
