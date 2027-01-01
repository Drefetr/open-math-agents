# Dense groups of prescribed labels or an order gain

A small packing of short paths forces a specific geometry on the
**same** independent labels. Almost all of them split into groups
in which almost every pair can be joined by a length-two path,
all interiors distinct across all groups. The groups also contain
complete subdivisions with polynomially many branches. These
conclusions survive a common deletion including the first packing.

The key is to inspect a set of sites on which almost no edge is
eligible. With high probability, almost every request there has at
most one frequently used label. Those single labels must account
for almost all the obstruction.

## 1. Statement

Let $H$ be four-clique-free of safe cap $C$, where safe sets avoid
triangles and edges in no triangle. Let $k=L(C)-|H|$ be the slack
to maximum order at this cap. Choose any $t$ independent labels
$I$ and **any** maximal distinct-pair packing of size $m$ as in
[RandomSiteEdges §2](RandomSiteEdges.md#2-charging-the-actual-contacts).
This can be all paths of lengths two or three, or the smaller list
of common neighbours, bare-contact paths and whole assigned triangles.
Keep the original statuses frozen. Write $D$ for the reserved points,
$|D|\le 3m$, and $F$ for the graph of used label pairs.

Suppose, for fixed $d,a\ge0$ and $\beta>0$, that
$$
 k+m=O(t^{3/2+d}),\qquad a+3d+2\beta<1/2.                 \tag{1}
$$
Allow an arbitrary further exterior deletion $Y$ of size
$O(t^{3/2+d+a})$. Outside $D\cup Y$ take any maximal packing of
common neighbours, with quota $b=\lfloor t^a\rfloor$ per label
pair and each point used at most once globally. Write $P$ for
its points and $O$ for the overlap graph of the surviving rows
$R_i=N_H(i)-(D\cup Y\cup P)$.

For every sufficiently small fixed $\epsilon>0$, all but $o(t)$
labels can be partitioned into groups of size
$$
                h=\lfloor t^{1/2-d-a-4\epsilon}\rfloor
$$
such that **each** group misses only an $O(t^{-\beta})$ fraction
of its pairs in $O$. Every present pair has its $b$ allocated
common neighbours in $P$ and a further witness outside $P$.
Only the allocated neighbours are asserted distinct simultaneously.

In particular every group contains a clique of order
$\Omega(t^\beta)$ in $O$. Indeed in its complement, taking vertices
first in their closed neighbourhood in a random order gives expected
size at least $h/(1+\text{average degree})$ by convexity. Here
$h\gg t^\beta$ for small enough $\epsilon$. Thus each clique has
$b$ simultaneous length-two routes per pair, with no inducedness
required. When $k+m=t^{3/2+o(1)}$, one can take **any**
$\beta<1/4$ for one route, or any $a+2\beta<1/2$ for polynomial
multiplicity, by choosing $d>0$ small.

Equivalently, failure to find even one such dense group in some
fixed positive fraction of the labels gives a cap-preserving
construction exceeding $L(C)$ under (1). We prove this directly.

## 2. A sample uniform over all candidate obstructions

Every pair sharing a point after $D$ belongs to $F$ by maximality.
Consequently $|P|\le bm$, $O\subseteq F$, and each edge of $O$
was saturated in the second packing. Suppose a set of at least
$\eta t$ labels, for fixed $\eta>0$, contains no required group.
Trim vertices of $O$-degree above $4m/(\eta t)$, leaving
$s\ge\eta t/2$ labels. The restricted overlap graph satisfies
$\Delta+1=O(t^{1/2+d})$ where $\Delta$ is its maximum degree.

Choose $\epsilon>0$ with $a+3d+2\beta+6\epsilon<1/2$.
Set
$$
 N=\lceil t^{3/2+d+a+2\epsilon}\rceil,\qquad
 r_0=t^{1-\epsilon},\qquad w=t^\beta.
$$
For each of $N$ sites independently draw a uniform $F$-independent
$q$-subset of the $s$ labels, with $q$ fixed and
$\epsilon(q-2)>2$. At least half of all $q$-sets qualify since
$m=o(s^2)$. With probability tending to one the following hold.

1. No $r\le r_0$ sites request fewer than $r$ distinct labels.
   The union bound for each $r$ is at most
   $[2e^2(N/s)(r/s)^{q-2}]^r$ as in RandomSiteEdges §1, summable
   to $o(1)$ since $s=\Theta(t)$.
2. Each label occurs at most $L=\lceil 10eqN/s\rceil$ times.
   Its inclusion probability is at most $2q/s$, so the union
   bound is at most $s(1/5)^L$.
3. For **every** label set of size at most
   $B=\lceil100q^2(\Delta+1)w\rceil$, fewer than $\lceil r_0/4\rceil$
   sites request two or more labels there. For a fixed set, the
   mean count is at most $2N\binom q2(B/s)^2$, which is
   $O(t^{1/2+3d+a+2\beta+2\epsilon})=o(r_0)$ by a power.
   The binomial union bound at $j=\lceil r_0/4\rceil$ is at most
   $(e\,\text{mean}/j)^j$. This beats the $\exp(O(B\log t))$
   choices since $B=o(r_0)$ by a power.

Fix such requests. Call a site pair eligible if the requests are
disjoint with no overlap edge between them.

## 3. Extracting distinct labels from a concentration of conflicts

Consider any $r_0<r\le s+1$ sites. Suppose fewer than $r^2/w$
unordered pairs are eligible. Count occurrences $n_i$ in these
sites and call label $i$ frequent when
$$
                n_i\ge r/(100q(\Delta+1)w).
$$
There are at most $B$ frequent labels. Discard sites with two or
more, retaining $r'\ge3r/4$. At most $r^2/(100w)$ site pairs
have a conflict involving an infrequent label. Indeed fix each of
the $qr$ occurrences in turn and count infrequent occurrences in
its closed overlap neighbourhood. This includes unequal-frequency
conflicts and repeated labels.

Give each retained site its unique frequent label if present.
For sites with none give each a different isolated dummy.
Apart from at most $2r^2/w$ pairs, assigned labels are distinct
and adjacent in $O$, counting equality as a failure. To see this,
a failure is eligible, has an infrequent conflict, or repeats a
frequent label. The last case costs at most $rL/2=o(r^2/w)$
since $wL/r=O(t^{-1/2+d+a+3\epsilon+\beta})=o(1)$.
For two independent uniform draws of retained sites, including
possible coincidence, failure probability is at most
$4r^2/(wr'^2)+1/r'\le 9/w$ for large $t$. Hence at most $9/w$
of the mass is dummy. Condition both draws to be real. The
resulting label distribution has failure probability at most
$12/w$ and maximum atom at most $2L/r$.

Draw $h$ distinct labels successively from that distribution,
renormalizing after each removal. Since $2hL/r=O(t^{-\epsilon})$,
each ordered pair of draws at specified positions has joint mass
on any $(i,j)$ bounded by four times the original product mass,
by conditioning on the respective pasts. Thus the expected
missing fraction is at most $48/w$. Some group realizes this,
a contradiction if we use $48/w$ as the required bound.

## 4. Installing the sites

Every large candidate set therefore has at least $r^2/w$ eligible
pairs. Keep eligible edges independently with probability
$p=100w\log t/r_0$. We have $Np^2=o(1)$ by the exponent choice.
Use the elementary local lemma argument of
[RandomSiteEdges §1](RandomSiteEdges.md#making-the-site-graph-triangle-free).
Bad events are triangles, with weight $2p^3$, and sets of
$r_0<r\le s+1$ sites with fewer than $r$ requested labels and
no retained edge. For such a set with $E$ eligible pairs use weight
$\exp(-pE/2)$. Their total weight is $o(1)$ since
$pE\ge100r\log t$ and $N\le t^2$. A triangle sees neighbouring
weight at most $6Np^3+o(1)$. A set event sees at most
$2ENp^3+o(1)=o(pE)$, counting **only its eligible variables**.
Thus multiplying each weight by the product of one minus the
neighbouring weights still dominates $p^3$ or $\exp(-pE)$
respectively. The count using $E$ matters when eligibility is sparse.

The resulting triangle-free site graph has the return count for
every independent set, by the small-set test and the absence of
large bad events. Anything larger contains an independent
$(s+1)$-set if independent. Replace the $s$ labels by these sites
after deleting $D\cup Y\cup P$, connecting each site to the union
of its requested rows. As proved in RandomSiteEdges §2, these
unions are originally safe with bare neighbours isolated.
Adjacent sites see disjoint rows. Hence no four-clique appears,
old bare edges stay bare, and site edges are bare. The old part
of any safe selection can take back all distinct requested labels
together in $H$, paying for all selected sites. This gives order
$$
 |H|+N-s-|D\cup Y\cup P|>L(C)
$$
since $k+s+3m+|Y|+bm=O(t^{3/2+d+a})$. This contradiction applies
inside every fixed positive fraction. Greedily take disjoint
groups until none remains. For every fixed $\eta>0$ the remainder
is eventually below $\eta t$, proving the assertion with one
common allocation $P$.

The conclusion concerns prescribed labels even far below the
linear-in-$C$ regime of [DensePools](DensePools.md). It does not
exclude these dense groups at Ramsey order. In particular the
allocated interiors need not form a safe set, and returning them
on the strength of their distinctness alone would be unjustified.

[Checks](dense_label_groups.py) test the extraction and allocation
steps. The asymptotic proof is on paper.
