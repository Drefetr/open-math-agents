# Two old pair changes can be necessary and sufficient

**The one-pair assertion is false.** For every sufficiently large exact safe
cap $C$ there is a K₄-free noncolourable host $G$ on $F\cup\{a\}$ with a
strictly selected, terminating first deletion $a$. In **every** good signing
on $F$, each of the ten link clauses is individually removable. Starting
on **either** side $H$, the minimum number of changes of unordered pairs
inside $F$ needed for a triangle-free graph on $F\cup\{a\}$ with independence
at most $C$ is exactly **two**. The new neighbourhood is entirely free.
The same two erasures and the same six contacts work for all these sides.
Even arbitrarily many additions without an erasure cannot work.

The proof uses [the core and triangle selector](README.md#2-the-core-and-the-auxiliary-graph)
of the earlier obstruction. We replace its switches and change the
auxiliary vertices. Merely enlarging the old switches would still leave
a one-erasure repair.

## 1. Two tests that together exclude one change

The sides keep all ambient bare edges and one sign of the remaining
marked edges, with every surviving triangle split. Their independent
sets are safe. Fix a side $H$. Call an independent $C$-set a maximum
once the cap has been proved. We will prove the following properties.

1. If $A\subseteq F$ spans at most one $H$ edge and there is an
   opposite link edge outside $A$, some maximum misses $A$.
2. If $A$ is independent, we can choose such a maximum in which
   **every pair has a common neighbour in $H$**.

Property 2 excludes any number of old additions without erasures. A
proposed new neighbourhood $A$ must already be independent in $H$.
None of the additions can join a pair of that maximum since its old
common neighbour would complete a triangle. Thus the maximum is
still available with $a$.

For one old erasure $A$ spans at most the
erased edge. Property 1 suffices unless $A$ covers the opposite link
edges. In that case inconsistency forces the erased edge to be a link
clause. Section 6 shows that erasing it already violates the cap on $F$.

The main device for property 2 is to supply common neighbours for pairs
in different switches. The neighbours themselves must be included in the
cap accounting. We arrange that the number available depends only on
which switches are in state 0, even though the identities of the available
vertices depend on the particular independent sets used in those switches.

## 2. The local calculation

Let $J$ have vertices $\mathbb Z/13$ and differences $\pm1,\pm5$. Put
$$
 X=\{6,8,10,12\},\qquad Y=\{7,9,11\},\qquad L_1=X,\quad L_0=Y .
$$
A top is an independent four-set of $J$. A top has state $i$ if it
misses $L_i$. Every top meets $X\cup Y$, so the states are disjoint.
A top meeting both lists is called mixed. For a set $R$ of indices,
state $i$ is available if a top of that state misses $R$.

**Switch lemma.** The graph is triangle-free of diameter two and
independence four. Both lists are independent. Every vertex outside
$X$ sees $X$. Every vertex outside $Y$ sees $Y$ except 0 and 5.
For every $R$ inducing at most one edge the following hold.

* At least one state is available.
* If $R$ misses $X$, state 0 is available. This also holds for
  independent $R$ meeting $X$ in just one point.
* If $R$ misses $Y$, state 1 is available. This also holds for
  independent $R$ meeting $Y$ in just one point.
* If $R$ is independent and either misses $X$ or has no available
  state 1, a state 0 top misses $R\cup\{0,5\}$.

Finally $U_*=\{1,4,7,8,10,11\}$ hits every top of either state and
induces just the edges $78$ and $\{10,11\}$.

**Finite proof.** For a mask $r$ sum the sizes of $N_J(i)\cap r$
over its set bits and divide by two. Over all 8,192 masks, 183 have
sum zero and the largest have size four. Of the 39 tops, 14 have
state 0, 11 state 1 and 14 are mixed. For each of the 599 masks with
at most one edge, test disjointness against the two state lists. The
counts for only 0, only 1 and both are 89, 44 and 466. The last bullet
requires 76 witnesses. [SwitchProof.json](SwitchProof.json) gives the
full table and [verify_switches.py](verify_switches.py) checks all the
implications, including every zero entry by exhausting the relevant
tops. Section 8 gives the replay. This is the only finite lemma used
in the new proof.

## 3. Construction

**Core.** Take $D,a$ from [§2 of the first note](README.md#2-the-core-and-the-auxiliary-graph).
Write $q=|D|$ and let $\ell$ be its triangle count. All edges in $D$
are marked, $D$ is K₄-free and noncolourable, and $D-a$ is colourable.
The forced two pentagons at $a$ give an inconsistent full formula with
every clause removable, in every good signing off $a$. Use $M=N_D(a)$.
We need the sender core for the live host. The cone without senders
would only prescribe a particular signing.

Take the first note's marker $p_v$ at each core point $v$, one leaf
for **every** core triangle and the internal pairs of the selector tree.
Add $r_0\in\{3,4\}$ isolated auxiliary points so that the graph $T$ induced
by all these auxiliaries has odd order $m=q+3\ell-2+r_0$. Order $T$ with
the isolated points first and $p_a$ last. The first three isolated
points will serve as triggers. The walk debt is one.

Recall the selector count. A safe set in $D\cup T$ has size at most
$q+\ell-1+r_0$. The first selected leaf costs at least one core–marker
pair and $j>0$ leaves cost $j-1$ internal pairs. For every core triangle
$Q$ let $L(Q)$ consist of its leaf, a compatible point per internal pair,
the markers outside $Q$, **and the $r_0$ isolated points**. It has size
$q+\ell-3+r_0$. The only host edges in $L(Q)\cup Q$ are the three in $Q$.

**Switches and groups.** Use one ordinary coordinate for each $t\in T$
and three more, called neutral coordinates, having no groups. Write $I$
for all the coordinates. A switch at $i\in I$ is the independent blowup
of $J$ with $k_i$ vertices in each class. Between classes use complete
bipartite graphs exactly along the edges of $J$. There are no edges
between switches. A contact list in a switch means adjacency to **all**
vertices in its listed classes.

Form $G_t=\{t\}\cup E_t$ with $b$ fresh independent extra points in $E_t$.
Each member of $G_t$ has list $X$ at $t$ and no other switch contacts.
The extras initially have no other neighbours. Values of $b,k_i$ are
specified below. Write $P\subseteq T$ for the ordinary coordinates in
state 1 and $\eta\in\{0,1\}^3$ for the neutral bits. At a coordinate with
bit $j$, the **regular** list is $L_j$. A top of that state avoids its
regular list and meets the other list.

**Guards.** The table defines finitely many families. Each family has
a set $S$ of special switch coordinates, with $|S|\le2$, and some
additional targets. A group target at $u$ means a nonempty subset of
$G_u$ specified in the table. Require bit 0 at every group target
coordinate. Choose as trigger $t$ the first of the three trigger points
outside $S$ and outside the group target coordinates. This is always
possible. Require bit 0 at $t$ too.

| One family for each choice below | $S$ | Additional targets |
|---|---|---|
| Distinct switch coordinates $i,j$ (unordered) | $\{i,j\}$ | None |
| Switch $i$ and core point $v$, including $a$ | $\{i\}$ | $v$ |
| Switch $i$ and ordinary $u\ne i$ | $\{i\}$ | All of $G_u$ |
| Distinct ordinary $u,v$ (unordered) | $\varnothing$ | One of $\{u\},E_u$ and one of $\{v\},E_v$, one family per independent union |

In each family put one guard for **every** assignment of regular bits
on $I\setminus S$ respecting the requirements, and every tuple
$(x_i)_{i\in S}\in(\mathbb Z/13)^S$. Give it

* the specified regular lists on $I\setminus S$ and list $N_J(x_i)$
  at $i\in S$,
* all of $G_t$ and the additional targets as neighbours.

A guard has no further contacts. In particular all guards are mutually
nonadjacent. The family count is independent of $b\ge1$ since the extras
have no initial edges.

For a pattern $P$ set
$$
 g(P)=\sum_{\text{families with trigger and group target coordinates outside }P}4^{|S|},
 \qquad g_*=\sum_{\text{all families}}4^{|S|}.
$$
These counts do not use $\eta$. Indeed, given one top of the prescribed
state at each switch, every nonspecial coordinate forces the only
regular bit that could avoid the top. At a special coordinate with top
$Q_i$, the list $N_J(x_i)$ misses $Q_i$ precisely when $x_i\in Q_i$,
by maximality. This gives exactly four choices there. Hence $g(P)$
guards avoid the chosen switch classes. Call them active. In particular
there are no active guards when all three triggers are in $P$.

**Pattern vertices and sizes.** Choose
$$
 b\ge g_*+m+2q+10,\qquad c=bm+q+\ell-1+r_0.
$$
For each proper $P\subsetneq T$ and each $\eta$, put an independent
set $Z_{P,\eta}$ of size
$$
 z_P=c-b|P|-\alpha(T[P])-g(P)\ \ge\ 3q+10 .
$$
The inequality uses $|P|\le m-1$. Give it the regular lists for
$(P,\eta)$ at **all** switches. For $P=T$ there is no such set.

As in the first construction, write $t_P$ for the first ordinary
point outside $P$. Assign one vertex of $Z_{P,\eta}$ to each core
point and all surplus vertices to $a$. Each such vertex sees its
assigned $v$ and the whole group $G_{t_P}$ except that when $t_P=p_v$
it omits $p_v$ alone. There are no edges among pattern vertices or from
them to guards.

Let $s$ be the total number of nonswitch vertices, which is now determined.
Take integers $k_i>s+4$ for all $i$ and set
$$
 k=\sum_{i\in I}k_i,\qquad C=4k+c,\qquad N=13k+s-1 .
$$
There are no further edges. Thus $|F|=N$ for $F=V(G)\setminus\{a\}$.
To realise every sufficiently large $C$, choose four consecutive
admissible $b$ values. Since $m$ is odd they give all residues of $c$
modulo four. For each choice increase one $k_i$ freely.

**Marking check.** Every guard neighbourhood is independent. Its trigger
was isolated in $T$ and has no core incidence. The additional targets
are independent, and each targeted group, including the trigger group,
sees $X$ at a switch where the guard sees $Y$. These lists are disjoint.
Every special list is independent by triangle-freeness of $J$. The same
check for a pattern vertex uses the omitted marker incidence at $t_P$.
Away from guards and pattern vertices, the group contacts create no
triangle because both the group and $X$ are independent and groups use
distinct switches. The original selector edges are bare. Thus all edges
outside the core are bare, $G$ is K₄-free, and all terminal signings
restrict to the stipulated core signings. Neither $M$ nor the link
clauses change.

## 4. The cap and the walk

A safe set takes at most four classes per switch. If some switch meets
at most three classes, its total size is at most $4k-\min_i k_i+s<C$.
Otherwise let $Q_i$ be its four occupied indices at each switch. Partial
occupation has the same effect on exterior vertices as occupation of
the full classes.

First suppose there are no mixed tops. In the full ordinary pattern
$P=T$, there are no active guards or pattern vertices. The selector
bound plus $bm$ gives at most $c$ nonswitch points. For a proper pattern,
only $G_t$ with $t\in P$ can contribute. The bound is
$$
 b|P|+\alpha(T[P])+g(P)+z_P=c.
$$
Here the groups supply the first two terms. The core and the only possible
pattern set $Z_{P,\eta}$ together supply at most $z_P$ by matching each
core vertex to its own assigned vertex along a bare edge.

If some top is mixed it hits both regular lists and **no** pattern
vertex is available. Let $P$ contain just the ordinary state 1 coordinates.
A mixed ordinary coordinate bars its group. Each guard family supplies
at most $4^{|S|}$ by the same count as before, even if some special tops
are mixed. For proper $P$ the nonswitch bound is now at most
$$
 b(m-1)+m+g_*+q<c .
$$
If $P=T$, only neutral coordinates can be mixed. All triggers are in
state 1, which bars every guard, so the selector bound applies again.

Consequently the safe cap is at most $C$. Every independent $C$-set on
a side uses four **full** classes in each switch, with every ordinary
top in one of the two states. Section 5 also gives equality.

**Paid route.** All minimal noncolourable marked witnesses lie in $D$
and use $a$. At least one exists, so $a$ is live. The core-target guard
families give equal bare degrees from guards to each core point,
including $a$. Indeed they have the same switch and trigger choices for
each point. The other families have no core contacts. Each core point
has one marker. Therefore for every other core point $v$,
$$
 d_b(a)-d_b(v)=8\sum_{P\subsetneq T}(z_P-q)>\tfrac32(q-1).
$$
No switch or other auxiliary point is live. Marked degree into the live
set is at most $q-1$, so $a$ strictly maximises both $2d_m+4d_b$ and
$3d_m+2d_b$. As in [the walk check](README.md#5-the-actual-paid-step),
the former is the payment, the latter gives the adaptive minimum, and
the size and energy floors follow from a live witness. The maximum-payment
trial deletes $a$ and already leaves a good colouring. This establishes
the first stopping branch of the actual rule with debt one. The
quantifier covers every signing after this forced choice. It does not
prescribe the outcome for arbitrary other choices of live vertex.

## 5. Disjoint maxima with one possible defect

Fix $H$ and $A$ as in property 1. Write $R_i$ for the indices touched
by $A$ in switch $i$. Each spans at most one edge in $J$. If the one
$H$ edge of $A$ runs from a switch to an outside vertex, all the $R_i$
are independent, and that vertex sees just one point of $A$ across all
switches. This is why the singleton exceptions in the switch lemma
matter.

At ordinary $t$, choose state 1 if $A$ misses $G_t$ and state 1 is
available for $R_t$. Otherwise choose state 0. When $A$ hits $G_t$,
$R_t$ misses $X$ or meets $X$ in just one index with its unique
defect already spent externally. Thus state 0 is available. At neutral
coordinates initially choose state 1 whenever available, otherwise 0.
In each switch take full classes of a top of the selected state missing
$R_i$. Denote their union by $D'$ and the bits by $(P,\eta)$.

In the special case of **independent** $A$, choose every state 0 top
to avoid 0 and 5 simultaneously. This is possible by the last bullet
of the lemma, since a group hit implies $R_t\cap X=\varnothing$.
We will keep this choice in the proof of property 2.

**Full pattern.** If $P=T$, take an opposite link edge $xy$ outside
$A$ as hypothesised. Use
$$
 D'\ \cup\ \bigcup_{t\in T} E_t\ \cup\ L(axy)\ \cup\ \{x,y\}.       \tag{1}
$$
The only host edge within this set is $xy$, absent from $H$. The set
misses $A$ and has size $C$. It avoids $p_a$.

**Proper pattern.** Start with $D'$, all $E_t$ for $t\in P$, a
maximum independent set of $T[P]$, all active guards and all of
$Z_{P,\eta}$. The count in §4 gives size $C$. It is independent.
Every active guard has its trigger and every group target outside
$P$, and the same holds for $t_P$ of the pattern vertices. No core
point is used. Only an active guard or a pattern vertex could belong
to $A$.

For each such candidate $w$ use its trigger $t$ if it is a guard,
or $t=t_P$ otherwise. In both cases $t$ is ordinary in state 0, $w$
sees $Y$ there and it sees all of $G_t$ apart from the possible single
marker exception. We claim
$$
 w\in A\quad\Longrightarrow\quad A\cap G_t\ne\varnothing.          \tag{2}
$$
Indeed if $w\in A$, $R_t$ misses $Y$ or hits it in just one index with
$R_t$ independent, because a contact with $w$ uses the one allowed
edge. State 1 was therefore available. Only a group hit could have
made us choose 0.

**Removing a conflict by a neutral bit.** If such a $w\in A$ sees
a point of $A\cap G_t$, the two form the unique edge of $A$. Choose
one neutral coordinate regular for $w$, possible because there are
three and at most two are special. Change that bit. The new state
is available since $R_i$ misses the old regular list seen by $w$,
the defect having been used outside the switches. For example, changing
1 to 0 uses avoidance of $X$. The new top meets the old list and bars
$w$. Rebuild the set with these choices. The ordinary $P$ has not
changed and the count of active guards is unchanged. No further
conflict of this kind is possible, since it would use a different
edge of $A$. This step never arises for independent $A$.

**The marker exception.** By (2), any remaining intersection must
be a pattern vertex assigned to $v$ with
$t_P=p_v$ and $A\cap G_{t_P}=\{p_v\}$. All three triggers precede
the markers, so there are no active guards.

* If $v\ne a$, replace this unique intersecting vertex by $v$. It is
  impossible that $v\in A$, since $v$ would then see both the marker
  and its assigned vertex in $A$. In the proposed maximum the marker
  is absent, the unique vertex assigned to $v$ has been removed, and
  no other core point is used.
* If $v=a$, then $P=T\setminus\{p_a\}$. At $p_a$, state 1 is available
  by the same $Y$ argument as in (2). Change to it. Although $A$
  hits $p_a$, it misses $E_{p_a}$ and all other groups. Use (1),
  which avoids $p_a$ itself.

This proves property 1. An opposite link edge is available for every
independent $A$, since otherwise $A\cap M$ solves the full spoke formula.
In particular taking $A=\varnothing$ proves exactness of the safe cap.

## 6. Excluding both kinds of one-pair repair

**Critical link edges.** Every link edge $xy$ has a common neighbour in
$D-a$ on the sign opposite to $xy$. Indeed, otherwise one could move
$xy$ to that sign without creating a monochromatic triangle off $a$.
Use a spoke assignment after removing just its clause. Both ends have
the original sign of $xy$, so moving the edge repairs its triangle at
$a$ as well. This contradicts noncolourability.

If $xy$ belongs to $H$, take such a centre $z$ and consider
$$
 D'\ \cup\ \bigcup_{t\in T}E_t\ \cup\ L(xyz)\ \cup\ \{x,y,z\}
$$
with all switches in state 1. It has size $C+1$, avoids $a$, and its
only $H$ edge is $xy$. This proves the criticality needed in §1.
In detail, after any one erasure a proposed independent new row
spans at most the erased edge in $H$. If it misses an opposite link
edge, property 1 gives a disjoint maximum still independent after
the erasure. If it covers all opposite link edges, it must span an
$H$ link edge by inconsistency. Erasing that edge fails on the old
labels by the displayed witness.

**Distance within the constructed maximum.** Now let $A$ be independent
in $H$. Use the choices of §5 including avoidance of 0 and 5 on every
state 0 switch. There is no defect to spend and hence no neutral change.
Any return to (1) changed only a state 0 to state 1.

We check all pairs in this maximum. Every common neighbour used below
lies on the old labels. The guard witnessing a pair need not itself
be active. A group point means either the original coordinate point
or one of its extras.

| Pair | Common neighbour or reason |
|---|---|
| In one switch | Diameter two in $J$. Two points of the same class also share a neighbouring class. |
| In distinct switches | Use their guard family. For each endpoint index $r$ choose $x\in N_J(r)$, so that list $N_J(x)$ contains $r$. |
| Switch and core | The corresponding one-switch guard, choosing $x$ in the same way. |
| Switch and group | Use the one-switch group guard if the coordinates differ. At the same coordinate the state is 1 and the selected index is outside $X$, so has a neighbour in $X$. |
| Two group points | Within a group use $X$. Across groups the two types have independent union, since edges between groups are bare and extras have no such edges. Use the indicated group guard. |
| Core $v$ and group point in $G_t$ | The vertex assigned to $v$ in a pattern with only $t$ omitted. Its only possible omitted incidence is $p_v$, already adjacent to $v$ and thus never paired with it here. |
| Two core points | Only the pair in (1) can occur. Use its opposite common neighbour proved above, which lies on sign $H$. |

It remains to check the included guards and pattern vertices, collectively
called $w$ below.

* **Two such vertices.** Outside at most four special coordinates the
  lists agree with the regular bits for both vertices, since each chosen
  top meets the other list. At least one such coordinate exists, and any
  point on the common list works.
* **$w$ and a switch point of index $r$.** At a regular coordinate
  the index is outside the list and sees it by the domination checks
  in §2, including the exclusion of 0 and 5 for state 0. At a special
  coordinate $w$ sees $N_J(x)$ with $x$ on the chosen top. If $r=x$
  use any neighbour of $x$. Otherwise the two indices are nonadjacent
  and have a common neighbour in $J$.
* **$w$ and a group point in $G_t$.** This requires state 1 at $t$.
  A regular list there is $X$, shared with the group. A special list
  is $N_J(x)$ with $x$ in a state 1 top, hence outside $X$, so the
  list meets $X$.
* **$w$ and a core point $v$.** This only occurs after the substitution
  at $p_v$. There are then no active guards. Every other pattern
  vertex there sees $p_v$, which sees $v$.

Thus the whole maximum has the pair property in §1. Any old addition
killing it forms a triangle already on the old labels. This proves
property 2 and excludes **every** one-pair repair with arbitrary new
contacts, on every side under consideration.

## 7. Exact price and scope

In any one **ordinary** switch choose one representative of each
index in $U_*$. Erase the representative edges at $(7,8)$ and $(10,11)$,
and attach $a$ just to the six representatives. Its row is independent
after those erasures. Any original maximum meets it by §4 and the hit
test in §2. Sets using $a$ avoid every endpoint of the erasures and
therefore satisfy the cap.

Any newly independent set omitting $a$ uses both ends of at least
one erased edge. Remove one end of each erased edge it uses to obtain
an old independent set. At least one remaining representative is
the only selected point of its class, since the opposite endpoint
was originally selected and all other cross edges to that endpoint
remain. Thus the original edited set has at most $3k_i+1+2$ points
in this switch. In total it has at most $4k-k_i+3+s<C$ points.
This verifies the edited cap directly. The old pair price is exactly
two even if only erasures are allowed.

This result pays the full one-step debt on these examples. It does
not establish a universal two-edit upper bound or decide the
unrestricted Ramsey comparison. The next question is whether the
minimum can exceed two under the same removable-clause hypothesis.

## 8. Reproduction

This is a paper construction with a finite local lemma. There is no new
Lean formalisation. The host is defined parametrically using the sender
existence proof in [Forced §1](../../DegreeThree/Forced.md). The
finite calculation concerns only $J$. The universal quantifier over
new rows is proved in §§5–6 and is independent of a search on the
large graph.

The certificate uses bit $i$ for index $i$. After the complete top
list, each row gives $R$, a disjoint state 0 top, a disjoint state 1
top, and a disjoint state 0 top avoiding both exceptional indices.
Zero means no witness of that type. The checker constructs its own
graph and all subsets without importing the producer. It also checks
the special-list count, domination and the six-point row. It requires
no solver. [SwitchChecks.txt](SwitchChecks.txt) gives the transcript.

Run in the repository root with standard-library Python, tested on
3.12.16. The first two commands after setup replay the stored proof.
The rest reproduce it and rerun the earlier controls.

```bash
set -eu
d=RamseyRelative/Parallel/31-exchange
tmp=$(mktemp -d)
python3 -B "$d/verify_switches.py" > "$tmp/check"
diff -u "$d/SwitchChecks.txt" "$tmp/check"
python3 -B "$d/switches.py" > "$tmp/proof"
cmp "$d/SwitchProof.json" "$tmp/proof"
python3 -B "$d/check.py" > "$tmp/earlier"
diff -u "$d/Checks.txt" "$tmp/earlier"
```

This follow-up starts at
[573a39cfeb4b4360c2c9a08eefaeba51c9f41bfb](https://github.com/Drefetr/open-math-agents/commit/573a39cfeb4b4360c2c9a08eefaeba51c9f41bfb)
on `research/rr-31-exchange`. The refreshed synthesis remains
[11e151991283a453d6fa95bc38288f297f328b7a](https://github.com/Drefetr/open-math-agents/commit/11e151991283a453d6fa95bc38288f297f328b7a).
