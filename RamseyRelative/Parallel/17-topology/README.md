# Seven sites of independence three

**Restricted positive theorem.** Suppose $p$ has just two exterior contacts,
both bare. Count the following across the four missing pairs, each on the
sign where it is missing.

* Count a pair once if its two signed rows have at least two common labels.
* Count a label once if it sees both members of a shore in the host, with
  one spoke opposite and the other retained on some sign. A bare second
  spoke counts as retained.

If the sum is at most **one**, a class 6 repair exists on at least one
sign. In particular singleton centres suffice in the absence of such
same-shore contacts. Section 3 proves the stronger version counting
only actual obstructions on tops. It also allows arbitrarily many marked
contacts at $p$ under an alternating-walk condition. Neither version needs
the four outside assumptions, saturation or criticality.

**Different contacts really can block different pairs.** [Example.md](Example.md)
gives one K₄-free host and signing where on **each** sign each missing
pair has a near whose only $p$-hit is blocked at both ends. The two pairs
use different hits. All four outside tests admit bipartite transversals
and none admits an independent one. Nevertheless both class 6 and the
repeated-anchor class 7 work on both signs, the latter for all eight choices
of repeated row. This separates simultaneous blockage from failure to pack.

The two-bare case without further conditions and the general implication
remain open here. Sections 1–4 are paper arguments. The example also uses
replayed finite premises. No Lean proof or change to any endpoint.

## Setting and inputs

Base `research/rr-12-synthesis` refreshed to
`c2abbfcc9dec9371162213c0e5f47e5d15284953`, identical to the reference.
No intervening changes. The target `research/rr-17-topology` was absent
and was created at that commit. Git transport failed certificate validation.
Work used a separate sparse checkout via GitHub, keeping the pinned
reports separate from the synthesis.

* [Split](../../Alternating/Split.md), [Seven §1](../../Private/Seven.md),
  [Boundary §4](../../Alternating/Boundary.md),
  [synthesis](../12-synthesis/README.md) and [Batches §§4–5](../12-synthesis/Batches.md)
  are at the base.
* [06 §§2–5](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/README.md)
  and [topology.py](https://github.com/Drefetr/open-math-agents/blob/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology/topology.py)
  supply the catalogue and two-list criterion.
  [04 §§1–3](https://github.com/Drefetr/open-math-agents/blob/457aa059d64c43eae3a9a307f44d8ac6e2f67cdc/RamseyRelative/Parallel/04-signed/README.md)
  supplies the opposite-witness method. We allow several centres, mixed
  spokes and a nonempty $p$ row.

Keep the marking in a finite K₄-free ambient graph of safe cap $C\ge4$.
Safety forbids bare edges and triangles. On $F$ of order $N$ fix a good
signing of the edges marked by ambient triangles. Each side $H$ retains
its sign and every bare edge. It is triangle-free and its independent
sets are safe. The root $r$ has in $F$ the bare neighbour $p$ and four
marked neighbours inducing the alternating square. Bareness excludes
contacts from $p$ to the square. Remove these six vertices to obtain $P$.

Work within a single $J=H[P]$ until explicitly comparing incidences.
Write $b=C-1$ and $m=C-3$. The root gives $\alpha(J)\le b$.
Tops and nears are **all** independent $b$-sets and $(b-1)$-sets of $J$.
Name the shores $a,a'$ and $c,c'$ with rows $A,A'$ and $D,D'$ in $P$,
and $E=N_H(p)\cap P$. The retained edges are $ac',a'c$. Each link row
is independent and hits every top. Each shore union hits every near,
by safely adding the root and respectively one or both shore vertices
to a missed trace as in Split. In particular matched rows are disjoint.
Write $\mathcal Q_{ac}$ for nears avoiding $A\cup D$, and similarly for
$a'c'$. Each meets $E$ by adding $p,a,c$ or $p,a',c'$ in $H$.
Write $\mathcal Q$ for their union.

A triangle-free site graph of independence three needs independent rows
disjoint on its edges. Its independent pairs must hit the tops jointly
and its independent triples the nears. These suffice since the exact
maximum using a given independent site set $I$ is
$|I|+\alpha(J[P-\bigcup_{i\in I}R_i])$. Thus all smaller ranks, including
$m$, are automatic. Each output has order $|P|+7=N+1$ and preserves $J$
induced. No assertion of safety in the edited graph is used.

## 1. Two packings on the same support

For a shore let $Z=P-(A\cup A')$. Try **every** ordered independent
$Y,V\subseteq Z$ with $B=Y\cup V$ hitting all tops. Equivalently use every
bipartite support with this property, flip its components independently
and assign each isolate left, right or both. The outside hypothesis ensures
choices. In the focus case none can put the whole support in one row.
Define
$$
 \mathcal F=\{I\text{ top}: I\cap Y=\varnothing\text{ or }I\cap V=\varnothing\}
 \cup\{I\text{ near}:I\cap B=\varnothing\}.
$$

Use class 7 with all six edges from $123$ to $uv$ and edges $1r_0,2s_0,r_0s_0$,
in site order $1,2,3,u,v,r_0,s_0$. The triples are
$123,23r_0,13s_0,uvr_0,uvs_0$. There is no triangle or independent four.

* The 06 packing uses $(A,A,A',Y,V,R,S)$. It works exactly for disjoint
  independent transversals $R,S$ of $\mathcal F$ in $P-A$. Repeat either
  anchor of either shore on either sign.
* **Different excluded rows.** Use $(A,A',T,Y,V,R,S)$ with $T$
  independent off $B$. Put $R\subseteq P-A$, $S\subseteq P-A'$, disjoint
  and independent. Both must hit $\mathcal F$ and every top missed by $T$.
  In addition $R$ must hit the nears missing $T\cup A'$ and $S$ those
  missing $T\cup A$. These tests are exact. The additional top demands
  are the pairs $3r_0,3s_0$ and the additional near demands are the
  second and third triples above. All remaining pairs use an anchor,
  the support or $\mathcal F$.

In particular take $T=E-B$. For disjoint $D',D$ one can use $R=D',S=D$
if both hit all nears missing $B$ and $E-B$ still hits $\mathcal Q$.
This allows the two families to require different contacts. With overlap,
retain $D'-D,D-D'$ respectively. Project the unmet demands **of each list**
onto $D'\cap D$. Assign a subset hitting the first projected list to $R$
and its complement hitting the second to $S$. This is exact for subrows
of these two containers by monotonicity. An empty projection fails.
The same splitting works for arbitrary pairs of independent containers
in the two domains. The top demands involving $T$ matter after a trim.

## 2. Using support labels to cover blocked nears

Use class 6 in catalogue order with
$$
 01,\ 02,\ 03,\ 14,\ 25,\ 36,\ 45,\ 46,
 \qquad (Y,T,A,A',V,D',D).
$$
Here allow $B=Y\sqcup V$ anywhere in $P$, bipartite with independent
parts, hitting all tops. Require $Y$ outside $A,A'$ and $V$ outside
$D,D'$. The triples are $056,123,126,135,156,234$. The graph is triangle-free
and none of those triples extends. The only top check without an original
row is $04$. With unchanged rows only $126,135$ require $T$, precisely
the two families $\mathcal Q$ of Boundary §4.

**Enlargement.** For each row of the first shore add every point of $V$
with no $J$-neighbour in that row. Do the same on the second shore with
$Y$. All four edited rows remain independent. Every new point avoids
the opposite shore's old rows, the two parts are disjoint, and the
old matched rows were disjoint. Hence all required disjointness persists.
Every former hit survives. Recompute $\mathcal Q^*$ with the enlarged
rows. It is a subfamily of $\mathcal Q$. The exact remaining requirement
is an independent $T\subseteq P-B$ hitting $\mathcal Q^*$.

This gives a joint test on **each** support from §1. For this second
construction forget its colouring and pin all points in $D\cup D'$ to
$Y$. Try all compatible component flips. A colouring exists unless two
pins are joined by an odd path. For general supports also pin
$A\cup A'$ to $V$, ruling out double pins and wrong path parities.
Isolates need only one colour here. Removing a duplicate cannot lose
the union test. Failure of all nine graphs entails **both** failures
in §1 on every ordered outside pair, and the following on every compatible
colouring, including those of larger and smaller supports.

Try $T=E-B$. If this fails, some $I\in\mathcal Q^*_{ac}$, up to renaming,
has
$$
 \varnothing\ne I\cap E\subseteq B,\qquad
 I\cap Y\subseteq N_J(D),\qquad I\cap V\subseteq N_J(A).                 \tag{1}
$$
Indeed otherwise the enlargement would have hit $I$. Thus an actual
contact must have a neighbour in the specific row to which its colour
allows addition. If $q\in I\cap Y$ also sees $c$ in the host, then
$cq$ is opposite and any such blocking edge $qf$, $f\in D$, is marked
through $c$ with $qf,cf$ chosen. The same holds for $V,a$. If $cq$ is
absent, no colour change for the blocker follows. Independently the
06 class 4 test forces **some** near for each missing pair with
$$
 \varnothing\ne I\cap E\subseteq
 (D'\cup N_J(A))\cap(A'\cup N_J(D)).                                    \tag{2}
$$
The traces in (1) and (2) need not coincide. Section 4 gives the class 4
argument and strengthens it by editing all four rows.

### Marked contacts at arbitrary degree

For every $I\in\mathcal Q^*$ there is a bare $p$-contact in $I$ or a
triangle $pij$ with $i,j\in I$ and $ij$ opposite. To see this insert
$p,a,c$ into the original near for $ac$. There is no bare violation at
$a,c$. A triangle using either against two exterior labels would be
monochromatic opposite. A triangle using both would have the same problem
because $ac$ is missing on this sign. Thus only $p$ can prevent the safe
insertion. A triangle at $p$ has at least one chosen spoke and disappears
as an independent pair on the other sign.

Use all bare $p$-contacts in these traces. On marked $p$-neighbours
require a vertex cover of the opposite edges just described, independent
in $J$, avoiding $B$. It suffices to keep these edges only for traces
without any bare $p$-contact. Bare contacts are isolated among $p$'s
neighbours. The old chosen marked spokes give a cover before excluding
$B$. Hence this sufficient test fails exactly if

* a required bare contact is in $B$, or
* there is an odd alternating walk between two marked $p$-neighbours
  in $B$, possibly the same one, beginning and ending with a required
  opposite edge and alternating with $J$-edges in the marked neighbourhood.

For the walk assertion, a required edge propagates exclusion to inclusion,
a $J$-edge inclusion to exclusion. Start with every forbidden label
excluded. A walk as stated gives a contradiction. Conversely if propagation
requires both values at a point, concatenate one path with the reverse
of the other to obtain such a walk. Otherwise keep the propagated values
and use the old cover elsewhere. Any clause with one forced value either
already holds or has forced its other end. This proves the assertion.
The test uses particular covers. Other independent transversals of
$\mathcal Q^*$ may still work.

## 3. Eight directed constructions and the two-contact theorem

A direction is a sign and one link vertex $w$. Its missing partner $u$
is determined. Write $W,U$ for their rows, $W',U'$ for their mates'
rows, and $K=W\cap U$. Take
$$
                    Y=W-K .
$$
It avoids $U,U'$ by the matching. Here $u$ supplies the first shore
in §2, $w$ the second. For every top $I$ missed by $Y$ form the list
$$
 L_I=\{j\in I:\text{ some } h\in I\cap K
          \text{ has }wj,hj\text{ both opposite}\}.
$$

**Witness lemma.** These lists are nonempty. Otherwise $r,w$ could
be inserted safely. In detail, all chosen contacts of $w$ in $I$
are marked through $wu$. The required triangle at $w$ must have an
opposite exterior edge $hj$ and a chosen spoke $wh$, hence $h\in K$.
The other label $j$ cannot see $u$ by K₄-freeness at $w,u,h,j$.
So $wj$ is opposite as well. In particular the top used for this
list is lost on the other sign. For fixed $h$ all such $j$ are
host-independent as common neighbours of $w,h$.

Seek an independent transversal $V$ of the lists $L_I-W'$, using only
their union. It automatically avoids $W$ and $Y$. Then $Y,V$ meet the
class 6 requirements before choosing $T$. This is a mixed choice of
outside rows. It extends the singleton-centre construction of 04.
The two ways the selector can fail give the following count.

1. If some $L_I\subseteq W'$, charge one label $j\in L_I$. This label
   sees both shore mates with $wj$ opposite and $w'j$ retained.
2. Otherwise take an inclusion-minimal transversal of the nonempty
   reduced lists. If no independent one exists, it contains a $J$-edge
   $jk$. Each endpoint has a private list meeting the transversal
   only there. Their witnessing centres $h,\ell$ are distinct by the
   witness lemma. Charge the missing pair. In fact $hj,jk,k\ell$ have
   signs opposite, chosen, opposite inside the ambient link of $w$.
   The chords $hk,\ell j$ are absent by K₄-freeness and $h\ell$ is
   absent since both see $w,u$. The two private tops need not coincide
   with any blocked near.

Let $\Delta$ count **distinct labels and distinct missing pairs**
charged, with the two kinds counted separately. Choose one charge per
failed direction. One can instead count every possible charge, or use
the simpler upper bound in the opening theorem. For every remaining
direction fix any successful selector. Test §2, including enlargement.

### Why two contacts cannot account for all failures with one charge

Label signs so the missing pairs on $+$ are $ac,a'c'$ and on $-$
are $ac',a'c$. Use this cyclic order of the eight directions:
$$
   (+,a),\ (-,a),\ (-,c),\ (+,c),\
   (+,a'),\ (-,a'),\ (-,c'),\ (+,c').
$$
Consecutive steps alternate switching sign at a vertex and following
a retained edge. Each missing pair accounts for at most two directions
at cyclic distance three. A charged label can concern only one shore.
Indeed it misses $u$ in the host and so cannot see both vertices of
the other shore. At each endpoint the opposite spoke fixes the sign.
If charged twice, the two spokes are marked in different colours, so
the two directions again have distance three.

For a contact $q$ of $p$, use the following **upper bound** on the
directions where it can obstruct. For sign $s$ it must belong to $E_s$
and avoid both rows of at least one missing pair, since it must occur
in a near of $\mathcal Q$. At the directed pair $w,u$ one of the following
must hold.

* $q\in Y$, so $wq$ is retained and $uq$ is absent on this side.
* $q\in V$, so $wq$ is opposite, $uq$ absent even in the host and
  $w'q$ absent on this side.

For a bare obstruction this follows immediately from §2. For the original
choice $E-B$ it applies to every hit of the missed near. For a marked
walk at least one endpoint is selected in the old cover, since otherwise
the walk already contradicts that cover. Its incident required edge
places it in a trace of $\mathcal Q^*$. Thus the same bound applies
to at least one actual marked contact, and (1)'s corresponding colour
blocker holds for that endpoint.

**Counting lemma.** A contact costs at most two directions on one sign.
Over both signs it costs at most three, and three must be consecutive
in the cyclic order.

For one missing pair the two endpoints cannot both count. If $q$ sees
both, at least one spoke is retained by triangle splitting. The second
bullet cannot apply, and the first applies at most once. If it sees
at most one endpoint, the conclusion is immediate. This gives two per
sign. For the total, consider the number of link vertices seen in $G$.

* Zero or one costs at most two. Seeing all four prevents avoidance of
  any missing pair.
* If three are seen, all spokes are marked. If both signs count,
  the pair with both endpoints seen on each sign cannot be avoided.
  Thus the lone seen endpoint of the other pair has an opposite spoke
  on that sign. The two lone endpoints, as the sign varies, are shore
  mates and their spoke colours differ. Each therefore has its mate
  retained when its own spoke is opposite. Neither can use the second
  bullet. Only the doubly seen pair can contribute on each sign.
* For two mates, if they are both retained on one sign that sign
  contributes nothing by avoidance. Otherwise on each sign with just
  one retained, only that one can contribute, by the mate condition.
  If neither is retained, both are retained on the other sign.
* For two cross endpoints, both spokes are marked. On the sign missing
  their pair they contribute at most one, and then the spokes are mixed.
  On the other sign the endpoints are joined by a retained edge.
  Thus three contributions occupy a retained step and one adjacent
  change of sign.

Now let $p$ have just two bare exterior contacts. Distinct labels may be
needed for the two missing pairs, even on both signs. Count the **union**
of their directions. They leave at least two. If exactly two remain,
the contacts used disjoint runs of three. The two remaining positions
are adjacent or antipodal, never at distance three. Thus one charge
cannot explain all remaining directions. This proves the opening theorem
and the sharper conclusion $\Delta\ge2$ in a failure. It does not assign
the same contact to both pairs.

### Removing the degree restriction

Here are two usable versions for arbitrary exterior degree at $p$.

* With $b_p$ bare and $d_p$ marked exterior contacts, failure requires
  $3b_p+2d_p+2\Delta\ge8$. A stronger check takes the union of the
  actual direction sets above and the directions charged. One may delete
  directions for which (1) has no applicable blocker for that contact,
  or use the actual missed-near test. These statements follow already
  from trying $E-B$.
* With at most two bare contacts and $\Delta\le1$ the theorem still
  holds with **arbitrarily many** marked contacts if no uncharged
  direction has the §2 marked walk for its chosen support. Indeed
  only the bare costs are then needed. A trace-free sufficient condition
  is that the graph on the marked $p$-neighbours in $P$ is bipartite
  and, for each link vertex $w$, all its neighbours there within each
  component lie on one side of that component. Both $Y$ and $V$ lie
  in $N_G(w)$, so no odd walk can join the forbidden endpoints.
  The side may depend on $w$ and the component.

Only incidences and their colours have been compared across signs.
All near and top lists above are formed separately on their own side.

### A separate consequence of the outside hypothesis

There is another unrestricted-degree case. Suppose on one sign two
distinct labels $x,y$ occur in every top and $N_J(x)\cap N_J(y)=\varnothing$.
Use any shore with a bipartite outside transversal and no independent
one. Tops exist, and both labels belong to the shore union, since
either singleton outside would suffice. Take an outside support with
parts $Y,V$ and discard all neighbours of $x,y$ from it. No top uses
those neighbours.

Use the class 6 edges of §2, now with rows
$
 (Y,\{x,y\},N_J(x)\cup\{y\},\{x\},V,N_J(y)\cup\{x\},\{y\}).
$
All rows are independent by triangle-freeness and the neighbourhood
hypothesis. The same hypothesis handles edge $25$. The other edges
are immediate from the discarded labels and $x,y$ lying outside the
support. A top hits sites $12356$ and at least one of $0,4$. A near
containing $x$ or $y$ hits respectively $135$ or $126$, each meeting
every independent triple. A near missing both must hit both
neighbourhoods since otherwise adding one gives a top missing the other.
So it hits $25$, again sufficient. This uses no condition on $p$.

## 4. A second use of the actual blocked labels

The following Boolean test can move marked blockers before paying for
$p$. It uses all four ambient links. For each link vertex $w$ make a
variable $z_{wq}$ for each ambient neighbour $q\in P$ of $w$. Its truth
puts $q$ in a new row $R_w$. Impose the following constraints.

* Include all bare $w$-neighbours. For each opposite exterior edge
  inside $N_G(w)\cap P$ include at least one endpoint in $R_w$.
* Forbid both ends of each $J$-edge in one row. Forbid the same label
  at both ends of each retained matching edge.

The original rows satisfy these constraints. Any solution ensures
the individual top and joint same-shore near tests, by safe insertion
of the root and the missed link vertex or vertices. A triangle with
the trace would use an opposite exterior edge, covered by the
corresponding row. No safety of the new graph is needed.

Fix the missing pair $ac$. Denote the four new rows by $X,X',F,F'$
for $a,a',c,c'$ respectively. Here are two alternative completions.

**Class 8.** For each $q$ in the ambient common neighbourhood of $a,c$
in $P$, exclude it from at least one of $X,F$. Thus $X,F$ are disjoint.
Use the 06 graph
$$
 01,\ 02,\ 13,\ 16,\ 24,\ 25,\ 34,\ 35,\ 46
 \quad\text{with rows}\quad (F,X,\varnothing,F,X'-F',F'-F,F').
$$
Indeed $45$ covers $X'$ because $F\cap X'=\varnothing$.
The independent triples $036,045,056,145,236$ cover either $F\cup F'$
or $X\cup X'$. All nonedges except $45$ have a top row. This allows
replacement contacts when a centre is lost.

**Class 4.** Instead require inclusion at one or both endpoints of every
such common label. This holds initially by triangle splitting. Also
enable $z_{aq},z_{cq}$ for each $q\in E$, even if an incidence is new,
with the same independence and matching exclusions. Require at least
one of these two variables for each $q\in E$. Then $X\cup F$ hits all
nears. Otherwise adding $p,a,c$ safely exceeds the cap. The common-label
clauses rule out triangles through $a,c$ together, and avoiding $E$
rules out a bare edge or triangle at $p$. Use the same seven rows with
$01,13$ replaced by $15$. The triples $013,014,123$ now use $X\cup F$,
and $036,045,056,236$ use $F\cup F'$. Edge disjointness follows from the
matching exclusions and differences. Both graphs are triangle-free
with no independent four by inspection of those lists.

In particular, merely adding the points of
$E-(D'\cup N_J(A))$ to $A$ and $E-(A'\cup N_J(D))$ to $D$ is legal.
It suffices that they jointly hit $\mathcal Q_{ac}$, by the same
class 4 graph. This proves (2). The Boolean test also permits changing
the old incidences creating these blocks.

**Checkable obstruction.** Represent each include-at-least-one clause
by a positive edge and each forbid-both by a negative edge. Treat
mandatory singletons as positive loops. For class 4 start before the
$E$ inclusion clauses, with any new incidences false. Choose one true
pin at $a$ or $c$ per contact. These choices work exactly when no two
pins, possibly equal, are joined by an odd alternating walk starting
and ending negative. This is the propagation proof in §2 with inclusion
and exclusion interchanged. For two bare labels try all four choices.
If both labels have an individually feasible endpoint but all choices
fail, every surviving choice for one conflicts with every surviving
choice for the other. A walk between different labels has a horizontal
step, hence an actual exterior edge. A positive horizontal step lies
in an ambient triangle at its row vertex and has the opposite sign.
Negative steps involving new incidences can be bare. For class 8 start
from the common base constraints and pin one endpoint false at each
common label, using the positive-first walk test. Failure forces these
walk obstructions on **every** missing pair as well as the §1–3 tests.

**Empty $E$ control.** The class 4 construction is then immediate.
One may even keep the old side as in 06 §4. Number the sites as root
0, $p=1$, retained spoke ends 2,3 and their matched partners 4,5.
Add site 6 joined to 1,4 with the row of 2. Its disjointness follows
from $E=\varnothing$ and the matching. Triples $056,256$ use the
missing pair $2,5$, whose nears would have needed $E$. Triple $236$
uses the spoke shore. All pairs using 6 have its top row. This is
class 2 of independence three.

## 5. Verification and scope

Run from the repository root with Python 3.10+ and assertions enabled.

```sh
set -eu
cd RamseyRelative/Parallel/17-topology
out=$(mktemp -d)
(python3 -B check.py && python3 -B example.py) > "$out/replay"
diff -u Checks.txt "$out/replay"
```

[Checks.txt](Checks.txt) is actual stdout. [check.py](check.py) checks
the class 6 and 7 templates on every rank hit mask and the walk test against
direct enumeration on four labels. It also checks the cyclic count
over all 61 locally allowed spoke types. In order $a,a',c,c'$ the
symbols `.+-b` mean absent, plus, minus, bare. Direction indices are
$0,1,2,3$ on plus and $4,5,6,7$ on minus in that vertex order.
When each missing pair can be avoided by at least one of the two
contacts in its sign, the only two-position remainders in the local
enumeration are antipodal. These are local possibilities, without
a claim that every pattern is realized.

On the abstract nine labels of Seven §3 it tries every ordered outside
pair, including overlaps, for both orders of both shores. `repeat` counts
successful ordered pairs. `middle` counts triples $(Y,V,T)$ tried in
the different-exclusion test and `split` counts successes there with
arbitrary $R,S$. Witnesses list $Y,V$ then any $T$, then $R,S$.
For example repeating 25 succeeds on six of 28 choices, repeating 46
on four. No success in the second test here says nothing against the
first. [Example.md](Example.md) describes the separate genuine-host
calculation, its explicit data and the parts proved analytically.

The outstanding implication is whether some sign **always** passes the
06 two-list test under the four outside hypotheses with independent
blockage. The criteria here require particular site templates or
row choices. Their failure would not reject the other choices in that
test. The example is a positive repair for one signing, with no claim
about all live routes, all signings, or the direct nine edges.
