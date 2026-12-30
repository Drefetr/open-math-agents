# One shared contact repairs the entire Blocker family

**Theorem.** For every [Blocker](Blocker.md) host ($t\ge40$) and each
of its four ordinary class choices, a single shared contact on one site
edge suffices. The output is $K_4$-free on the same $2t+121$ vertices,
has safe cap exactly $C=t+50$ and strictly fewer marked edges. At $t=40$
the cap stays 90 and the unordered mark count falls from 1165 to 600.

The repair minimizes **both** the number of added contacts (five) and
the increase over the ordinary output's mark count (six). These minima
allow arbitrary rows at all sites, including overlaps on any site edges.
We keep the Guard site graph, prescribed contacts and induced graph on D.
Only site-to-exterior edges may be added. Marks everywhere are recomputed.

## The five additions

Use the labels and parts of [the construction](Blocker.md#graph).
Choose $b\in B_1$, $c\in U_2$, distinct $v_0,v_1\in V_2$ and $w\in W_2$.
The table gives every extra contact.

| Site | Add |
|---|---|
| 0 | $v_0$ |
| 1 | $v_1$ |
| 3 | $w$ |
| 14 | $b,c$ |

Sites 0, 1 and 3 originally have empty rows. Their new spokes are bare,
including at the adjacent sites 0 and 1 since their points are distinct.
Site 14 starts with Q. Its only overlap along a site edge is b with
site 4, the only B site adjacent to 14. This remains true if $s_u$ or
$s_x$ is included in its respective ordinary class.

Inside the final row at 14 the only edges join c to $b,q_0,q_1$.
Each already has a witness in D. Use d for $bc$, a point of $W_2$
for $cq_0$ and a point of $V_2$ for $cq_1$. Thus exterior marks do
not change. The new triangles are precisely those three edges with 14,
and $\{4,14,b\}$. No site row contains a triangle, the common row on
the sole shared edge is a singleton and the site graph is triangle-free.
This proves clique exclusion. The six new marks are
$$
 (4,14),\ (4,b),\ (14,b),\ (14,c),\ (14,q_0),\ (14,q_1).
$$
The ordinary output marks are exactly the intrinsic marks of D. Even
the twelve deleted hub and cycle edges give more than six distinct
lost marks, since each cycle edge lies in its hub triangle.

## Cap proof

Let E be the exterior part and I the site part of a safe output
selection. Write $k=|I|$. E is intrinsically safe in D. I avoids all
site edges except that it may contain both 4 and 14. This exception
matters, since it introduces 28 additional site sets. In the upper
bound we may ignore the further prohibition on taking b with both sites.

Here are the site facts used below. The [verifier](shared.py) enumerates
the $2^{15}$ subsets against the masks in
[bare.py](../../JointRepair/bare.py) with just edge $4,14$ removed.
Of the 394 sets avoiding the remaining edges, all have $k\le6$ and
$$
 k\le 3+\mathbf1_{I\cap\{8,9,10,11\}\ne\varnothing}+q(I),
$$
where $q(I)=4$ if 12 or 13 occurs, $2$ if 14 occurs without either,
and zero otherwise. Outside the B and H groups the only sets of size
at least four are
$$
 \{0,6,7,14\},\quad\{0,6,12,14\},\quad
 \{0,3,6,12\},\quad\{1,3,6,12\}.
$$

The two arms $A\cup\{s_u\}$ and B contribute at most t in total by
the bare joins in Blocker. We count $s_x$ in the first block throughout.

**If E misses $H_0$**, each part T and its independent replacement
$F_T$ contribute at most $|T|$ by their bare join, giving 30 in all.
S together with $z,r,d$ contributes at most 12. Allow four for Q and
one for p. Thus $|E|\le t+47=C-3$. A site in the H group excludes p,
and the Q sites exclude at least $q(I)$ points of Q since the only
marked Q spokes are from 14 to $q_0,q_1$. The displayed inequality
pays for I, including every newly available set.

**If E hits $H_0$**, its bare joins exclude $F_*,S,Q,A_0$. Allow 26
for $H_0$, one for p and 20 for the two blocks, each meeting at most
two parts. If $B_0$ is absent, the arms contribute at most 23, so even
adding $z,r,d$ and six sites gives at most 79. Otherwise the first arm
and r are excluded by $B_0$. No B or H site can occur since all their
spokes to $B_0,H_0$ respectively are bare. Hence $k\le4$.

With $B_0$ present, missing either $B_1$ or $B_2$ costs ten points,
more than enough for $z,d$ and the fourth site. If both are hit,
z is excluded by its bare join to $B_1$. Taking d would exclude both
$U_2,V_2$ by triangles with the selected $B_1,B_2$ points, losing nine
for a gain of one. Thus an excess requires $k=4$, all of B and two
**whole** parts per block.

For either four-list with 14, site 0 excludes $v_0$ and site 14
excludes c by the triangle with b. The second block cannot fill two
parts. For the other two lists, site 3 excludes w and site 0 or 1
excludes a V point. Again the second block falls short. This proves
the upper bound.

Equality is attained by B, H, $U_1,V_1,V_2,W_2$ and sites 12, 13, 14.
The old portion is a maximum Blocker trace. The contact b at 14 is
marked via the unselected site 4, and c is absent.

## Why the costs are sharp

Compare arbitrary augmentations to the ordinary output. Marks can only
be gained, since all ordinary edges stay in place. We use two independent
lists
$$
 L=\{0,6,7,14\},\qquad J=\{1,3,6,12\}.
$$
The nine Blocker traces consist of B and H and any two whole parts per
block. Each remains safe on its own after every augmentation, since
no exterior edge is added or removed. A repair must prevent each list
from accompanying every one of these traces. The letters here denote
site lists, independently of the earlier host notation.

Every site in $L\cup J$ has a neighbour in each of the B and H groups.
Any contact it acquires in $B\cup H$ is therefore marked. This core is
independent. For a site bearing A or Q (6, 7, 12, 14), every block contact
is also marked via a prescribed neighbour. Such a site can meet at most
one part per block by the common-neighbour four-clique argument of
[Blocker](Blocker.md#why-the-obstruction-works). Its only possible
obstruction on a trace is consequently a triangle through an edge
joining $B_1$ to $U_2$ or $B_2$ to $V_2$. This requires **two added
contacts at the same site**. These are the only edges from the fixed
core into the blocks. An edge of a list cannot itself create a triangle,
since the lists were independent before any added spokes.

**Six marks.** Consider L. If a site bearing A or Q has one of the
two-contact obstructions just described, both added spokes are marked.
The block point sees two compulsory points in the site's ordinary A or
Q class, marking those two prescribed spokes. Sharing the B point with
an adjacent B site marks the site edge and the B site's spoke to that
point. These are six distinct gains.

Otherwise only site 0 can prevent L from returning. It can touch at
most two parts of each block by clique exclusion. In the first block
omit a touched part if possible. Any surviving contact is marked via a
contact in the omitted part, and there are no edges to the fixed core.
In the second block the same rule works unless site 0 touches **both**
$U_2,V_2$ and sees a corresponding point of each of $B_1,B_2$. Indeed
with two touched parts one can retain either one with the untouched
part, and only a core edge to the retained part can then interfere.
In the exceptional case at least four spokes at 0 are marked, and the
two B points also mark their spokes to 4 and the edge $0,4$. This
already costs seven.

**Five additions.** L requires at least three additions at its sites.
With at most two, either an A or Q site has the two-contact obstruction
and we omit its touched part, or site 0 alone matters and the preceding
omission argument succeeds. J needs at least two additions, since a
single new block contact can be omitted and a single core contact is
marked. These counts ignore useless additions outside the traces.

Suppose there were at most four additions in total. The only common
site of L and J is 6. Unless it has a two-contact obstruction, it cannot
interfere with any trace and the counts three and two apply on disjoint
sets of sites. If it has such an obstruction, it still cannot block all
traces alone. Omit the single part of the second block touched at 6.
Thus each list needs at least one addition off 6, leaving exactly two at
6 and no additions outside $L\cup J$.

Write $b'$ for the B point of this forced pair at 6. Now use the opposite
trace
$$
 S\cup F_*\cup Q\cup\{p\}\cup A\cup\{s_u\}.
$$
It has size $C-3$. Adjoin $b'$ and the three B sites 2, 4, 5.
The only neighbours of $b'$ in the trace lie in $A_0\setminus D_A$,
which is independent. Every such edge is now marked via 6. Sites
2, 4, 5 are independent and have no added contacts, and their only
selected neighbour is $b'$. Their spokes to it are marked via 6 as
well. This gives a safe selection of size $C+1$, a contradiction.
The argument allows arbitrary partial contacts and arbitrary promotions
of exterior marks.

## Replay and independent cap audit

Run Python 3.10+ with assertions from this directory. [shared.py](shared.py)
uses the Blocker constructor and pinned JointRepair helpers. It compares
the entire marked-edge sets, checks the common rows, audits clique
exclusion and enumerates the site bounds. It verifies the opposite
witness for all $2\cdot10\cdot9=180$ possible pairs at 6, for each
enlargement. Additional spokes outside the selected sites cannot spoil
that witness, since they only add possible support.

For an independent upper-bound check the script runs the exact
[guard.cap](../../JointRepair/guard.py) recursion on the input and all four
outputs. It combines identical open neighbourhoods into weighted classes
and exhausts the two choices of keeping or deleting a class to avoid bare
pairs and triangles. The check at 40 also lifts directly to larger t.
Each increment adds one twin in $A_0\setminus D_A$ and one in $B_0$,
with a bare edge between the newcomers. Old edge support is unchanged
since both classes were already present. Thus the cap grows by at most
one, and the displayed witness grows by one.

~~~text
python -B shared.py
site sets 394 using both 4 and 14 28 critical 4
t 40 order 201 4 enlargements, input and output cap 90 marks 1165 to 600 site-6 pairs per enlargement 180
t 41 order 203 4 enlargements, input and output cap 91 marks 1169 to 600 site-6 pairs per enlargement 180
~~~

This is a paper argument with finite site checks and a separate exact
cap audit. No new compiled Lean result is claimed. The strict mark
decrease excludes this particular family from minimum-marked failures
at the stated order and cap. Whether arbitrary mixed hosts admit such a
repair remains open.
