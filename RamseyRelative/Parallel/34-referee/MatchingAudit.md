# Matching · signed equality and all eight obstruction lists

Write **M** for [Matching](../24-synthesis/Matching.md), **16** for
[Separation](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md)
and **Core** for [Example §§1–2](../../Bipartite/Example.md).

| Claim | Hypotheses and dependencies | Verdict and scope |
|---|---|---|
| M §1, prescribed graph | Large $h$, Core without extra modules, 16 §§2–3 | Pass. K₄-free with a good signing, all labels retained |
| M §1, extra exclusions | Eight reserved $F$ labels, 16 §4 | Pass. Four simultaneous tests survive. The bound per source depends on the destination list |
| M §1, cap and outside | Previous two rows, Core rigidity, 16 §§3,5 | Pass. Connected host, exact cap, minimum two on four sign/shore choices of the displayed signing |
| M §2 | One sign and ordered mate pair, 16 §3 losses | Pass. Exactly the stated $2^k$ nears miss the six points |
| M §3, minimality | Original individual hits as in [21](https://github.com/Drefetr/open-math-agents/blob/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search/README.md), anchors and triangle rules fixed, $xv$ deleted, $T$ empty | Pass even for free $Y$. Unique inclusion-minimal infeasible sublist separately on each order |
| M §3, positive rows | Same instances, allow $T$ | Pass with $Y$ empty and one actual bare contact. Another assignment per order handles the direct graph and all nine single deletions |
| M §4, seven sites | Free rows, triangle-free site graph with independence three | Pass. Same induced exterior, no anchor constraint |
| M §4, induced extension | Both entire sides, identical new incidences, independent new vertices | Pass for $\lfloor n/1000\rfloor$. Sharp values with and without boundary contacts in [README](README.md) |

## 1. Prescribed graph and charges

Use
$$
 n=h^{20},\quad f=\lfloor n/4\rfloor,\quad d=9\lfloor n/9000\rfloor,\quad
 b=2n+33,\quad C=b+1,\quad r=n-f-d+11,\quad k=r+1 .
$$
Here $r$ counts private pairs. Write $o$ for the root. The four links
have two constant spoke colours by shore, and their edge colours are
$1\oplus i\oplus j$ in local indices. Hence all root triangles split
and each side has a perfect matching on the boundary using $op$.

**Core.** At each link the two cores give 12 bare guard contacts and
$4+2$ marked contacts of each sign. Two bare contacts from the other
shore's $B$ pairs bring the signed row to $|L_i^s|=n+f+d+20$.
No exterior point meets two links of one shore.
The two ends of each of eight bare slots have disjoint boundary
contacts and no common internal neighbour. Among $h$ points a
same-state edge uses different indices in a small column, precluding
a common third $h$. An opposite-state nonmatching edge uses the same
index and at least one large column. Its common neighbours are its guard
and own link, nonadjacent. The remaining triangles are the small-column
pairs with the other link and the individual small-column points with
both links. The guard triangles have both guard colours, and the own-link
triangles have both spoke colours. On a small-column pair the other
link sees different colours. On each two-link triangle the cross
contact has the opposite colour to the link edge. No triangle has
a common fourth point. These types and the root triangles account for every core mark.

The slots and 24 guards give the safe bound 32. With at most one
loss every occupied slot has the same state. State zero forces zero
along each present directed guard constraint between occupied slots.
The large columns form a bidirected four-cycle, each small slot has
two bidirectional attachments to it, and deleting a slot or a single
arc leaves strong connectivity. At least one full small column remains
at loss one and both remain at loss zero. Their triangles exclude that
many opposite links. Thus opposite links cost at least their number in
core losses. This is an ambient argument.

**Helpers and private pairs.** At fixed $i,s$ an opposite contact in
$M_i^{1-s}$ has four helpers of $D_i^s$. The shifts $1,2,3,4$ modulo
nine on both sides request exactly one direction per cross pair within
a block. Each helper has four new users and at most one old user.
A triangle of contacts using a new point would require two adjacent
opposite-colour new neighbours or an old user seen by a new neighbour.
The first is impossible, and the second would require the old user's
spoke to have two colours at this link. All these helper edges are
marked through $i$ with different spoke colours. None can be in a K₄
there.

For each of the two helper pairs of a user $a$, the private endpoints
$z_0,z_1$ create exactly the triangles with $a$ and the respective
helper, and the triangles on $z_0z_1$ with $a$ or either guard.
All split. No helper sees the other endpoint, guards miss $a$ and the
helpers, and neither endpoint sees $i$. Penalties have one distinct
external contact per end, and the plain pairs have none. The $B_i$
ends see different links. The four distinguished $S$ points touching
$p$ are separate from all guards. This leaves all prescribed bare edges
bare and excludes every new K₄. The guard cost is $8(d+6)<f$ over
both signs per link. The pair cost per sign is at most
$2(d+6)+10d<r$.

**Loss lemma.** Budget $b-1=|L_i^s|+r+1$ on
$L_i^s\cup H_i^s\cup B_i$. Bundle a guarded pair with its two private
guards, of total budget three. Two endpoints exclude both guards by
triangles. Full budget requires both guards and one endpoint. Every
other private pair and $B_i$ have budget one.

Allow also the opposite contacts $M_i^{1-s}$. Each selected one with
a deficient guarded group spends one loss of its own. Among the rest,
while two share a helper, remove one from the accounting list and
charge it to their empty penalty pair. Both users were selected in the
original set, and no conflict is charged twice. Each remaining user
forces a missing helper in each of its two full groups by a triangle,
and the remaining helper lists are disjoint.
If $g$ helpers are absent, these final users number at most $g/2$.
Thus **after paying every extra contact**, at least $g/2$ loss remains
in addition to all losses of $F_i$, unguarded $S_i$ and $B_i$. This
does not require independence on a side.

## 2. Sampling, deletion and the whole cap

Protect both top supports (the two $F$ pools of one shore, its entire
core and both $q$ points), and all eight supports
$L_i^s\cup H_i^s\cup B_i$. Use only exterior nonedges with no prescribed
common neighbour anywhere. In addition protect all pairs among the
eight reserved pool points and from those points to every private pair
and every $B$ pair. There are no prescribed edges of these types.

| Test of 16 §4 | Eligibility after the extra exclusions |
|---|---|
| 1. Incompatible large classes, $e=\lceil10^{-7}n\rceil$ labels each | No common link, bounded prescribed exterior degree, four $p$ contacts. Only $O(n)$ lost pairs even with the extra bans, so $e^2-O(n)$ eligible |
| 2. Outside a top support into its two pools, up to $.02n$ sources | A source is in protected link supports at at most one of these two links. Even a $B$ endpoint belongs at its own index and just one opposite index. The other pool retains $n-O(1)$ destinations. At most eight more are lost, even for a reserved source, since neither private nor $B$ points are destinations |
| 3. Outside $R_i=L_i^0\cup L_i^1\cup H_i^0\cup H_i^1\cup B_i$ into ordinary $S_i$, up to $.02n$ | No contact to $i$ and no shared protected support. At least $f-8(d+6)-O(1)$ partners, no new losses |
| 4. $H_i^{1-s}$ into $D_i^s$, up to $e$ | No source boundary contact or shared protected support. At least $d-O(1)$ partners, no new losses |

There is **no** bounded loss per reserved point into private classes in
general. Only the aggregate bound is needed in test 1.
The prescribed exterior degree is bounded, including penalty contacts
since each user has at most $4(5-1)$ conflicts per list and core points
work at at most two links.

Sample independently at $\rho=h^{-19}$. The first means are
$\Omega(nh)$ against $\exp(O(n))$ choices. In tests 2–4 exclude any
$10j$ destinations for $j$ sources. At least $.0005n$ candidates per
source remain, so the mean is $\Omega(jh)$ against
$\exp(O(j\log h))$ choices. Sources and destinations are disjoint.
The binomial lower tail at half the mean is at most $\exp(-\mu/8)$,
summable over all tests. A binomial upper tail also bounds the maximum
sampled star by $O(h)$ with probability tending to one.

Delete all sampled edges in triangles. A single sampled edge cannot
complete a prescribed wedge. At a centre condition **only** on its
sampled star of size $O(h)$. The conditional mean for sampled edges
within its leaves or from leaves to prescribed exterior neighbours
of the centre is $O(h^2\rho)$. The fourth factorial moment bounds
the chance of at least four by $O(h^{-68})$ per centre. For prescribed
edges among sampled leaves, two disjoint ones anywhere cost
$O(n^3\rho^4)=o(1)$ by a union bound. If present, one such edge meets
all the rest, bounding their number by twice the prescribed degree.
These cases exhaust every triangle losing a star edge, including one
with a prescribed edge incident to the centre. Thus simultaneous losses
are $O(1)$ per vertex with high probability, negligible in all four
tests. The surviving edges are bare and keep the prescribed marking
intact. Test 3 connects every private point and each $q$ to some $S_j$
by choosing $j$ with that point outside $R_j$. Every other exterior
point touches a link. This proves ambient connectivity.

**Cap.** A safe exterior trace $I$ has no added edge. Call a large class
present at $e$ points. The present classes lie within two $F$ pools of
one shore or within $F_i,S_i,H_i^\sigma$. Indeed two different $F$
classes can coexist only as mates, and each $S$ or private class
restricts the index and permits at most one private sign. Outside the
present classes there are at most $16e+8d+90<.01n$ points. For
$|I|>b-.01n$ the list must be complete, as even the largest proper
sublist contributes at most
$n+r+2(d+6)+.01n=(1.761+o(1))n$ including exceptions. Only guarded
pairs may give two.

* In the top case let $j$ count outsiders from the top support. With
  $F$ loss $u_F$ across its pools,
  $|I|\le b+j-u_F$ and $u_F\ge10j$. At $|I|>b-5$ this forces $j=0$.
  A selected own link costs a distinct pool omission and each opposite
  link is paid by the core. At most one of $o,p$ is possible.
* In the link case let $j=|I-R_i|$, $u=|I\cap H_i^{1-\sigma}|$.
  Here $j<.02n$, $u<e$. Test 3 costs $10j$ ordinary $S_i$ points,
  test 4 gives $g\ge10u$. The loss lemma and the $j+u$ extra labels
  give $|I|\le b-1-9j-4u-u_F$ with $u_F$ now the loss in $F_i$.
  At $|I|>b-5$, $j=u=0$. Link $i$ costs a pool omission, $p$ the
  distinguished point, and taking both opposite links costs the $B_i$
  unit. These charges are distinct and unused. The two unpaid places
  suffice for the mate and one opposite link, or for the root and at
  most one such link since a cross pair with the root forms a triangle.

At $|I|\le b-5$ all six fit numerically. This proves the ambient bound
$C$, including sets using both colours of spokes.
For either sign and shore take its two full pools, all 24 guards of
its core, its eight $h$ points of this sign and either $q$ endpoint.
This independent top takes $o$, attaining $C$. Its projection
off that shore is the chosen singleton. All signed tops are in the
top case and contain a $q$ point, so the bare pair is a transversal
and both endpoints are mandatory outside. The four minima are two,
without saturation.

## 3. Signed equality and the unique minimal list

Freeze the sign $s$ and the order $x=a,z=i$ on one shore. Write
$A=L_a^s,A'=L_i^s$. In the induced signed exterior
$\mathcal M=H_i^s\cup B_i$ consists of $k$ disjoint edges, off both
rows. They have no retained incidence to $A'$. The guarded endpoints
touch users, helpers and guards only in sign $1-s$, the penalties touch
opposite contacts only, and the sampled edges avoid the protected
support. Thus $A'$ together with one end per pair gives an independent
near $I_\epsilon$ missing $A$. Write $V_0$ for both reserved points in
each of the three pools other than $F_i$. They avoid $A'$ and all
endpoints as labels. The six points are mutually nonadjacent and have
no edges to the endpoints by the extra bans.

A near in the top case misses at most one pool point in total. Every
shore includes a pool contributing two points of $V_0$. In the link
case equality at $b-1$ gives $j=u=u_F=0$ by §2. The full dominant
pool must be $F_i$ to miss $V_0$. If its private sign is $\sigma\ne s$,
each of $2(d+6)$ guarded groups induces all four guard-to-end edges
in sign $s$. Even allowing both ends, the group takes at most two
of its budget three. Just $d+6$ extra opposite contacts exist, so
equality fails **before** charging them. For $\sigma=s$ the unspent
$g/2$ forces every helper, and no opposite contact can coexist with
its four selected neighbours on this sign. Every budget now has
to be full. This forces all of $A'$ and exactly one endpoint per pair.
Conversely these nears all miss $V_0$. The same proof at size $b-2$
in the link case forces the right sign and $g\le2$, hence still no
opposite contact.

An individual original requirement consists of an independent site
mask of size $d_0\ge2$ and one independent trace of size $C+1-d_0$,
with the demand that the row union hit that trace. Keep all row
domains and triangle tests fixed. With $xv$ removed and $T$ empty,
$zv$ makes $V$ miss $A'$, and independence leaves an endpoint off $V$
in every pair. These endpoints give a missed $xvt$ test for any choice
of $Y,U,W$. This proves infeasibility of just the displayed list.

For a prescribed miss put in $V$ the six points and exactly the
complementary endpoints. This row is independent and off $A'$.
It meets all tops, and the only near it misses is that $I_\epsilon$.
Take $U=W$ to be three nonreserved points from each pool, jointly
independent, with $Y=T=\varnothing$. These rows avoid $V$ as sets.
The pool choices need no avoidance of neighbours of $V$. There are
no prescribed exterior edges at pool points and the $O(h^3)$ maximum
added degree allows the constant number of greedy choices. Each
of $U,W$ meets all three ranks by the $u_F$ bounds.

| Rank | All masks for the deletion | Payment |
|---|---|---|
| Top | $xz,xu,xv,xw,xt,zu,zw,zt$ | An anchor |
| Top | $yu,yw,uw$ | $U$ or $W$ |
| Top | $yv,vt$ | $V$ |
| Near | $xzu,xzw,xuw,yuw,zuw$ | $U$ or $W$ |
| Near | $xzt$ | The two original anchors |
| Near | $xvt$ | All but $I_\epsilon$ by $V$ |
| Lower | $xzuw$ | $U$ or $W$ |

There is no larger mask. Each infeasible sublist must therefore
contain every listed $xvt$ requirement on the matching family, proving
uniqueness for either choice of the domain of $Y$. The count is
$2^k$ with $k=n-f-d+12$ and $k/C\to(1-1/4-1/1000)/2=0.3745$.
This concerns original requirements before compression. It gives no
lower bound on the length of a structural proof.

Replace $V$ by $V_0$ and put the distinguished point of $S_i$ in $T$.
It belongs to $A'$ and to the actual $E$ by bare edges. It misses
$U,W,Y$ as required. This pays every $I_\epsilon$ and leaves the
other payments intact. Thus the minimum is one, with $Y$ empty or
free. The point depends on $i$. All quantifiers hold separately on
each of the eight orders of this one signing.

## 4. Other positive comparisons

For the direct graph and all nine single deletions, fix one order.
Keep the anchors, put opposite $q$ endpoints at $Y,V$ and take
respectively two and three points per pool at $T$ and $U=W$, distinct
between those choices and jointly independent. All retained triangle
tests hold already on the direct graph. The direct masks are the table
above minus $xv,xvt$. The pair $yv$ uses the compulsory $q$ endpoint,
$vt$ uses $T$ and the other payments remain valid. The following are
**all** additions to the direct masks, by including both ends of the
deleted edge and excluding their other neighbours.

| Erased | Pairs | Triples | Four-sets |
|---|---|---|---|
| $xy$ | $xy$ | $xyu,xyw$ | $xyuw$ |
| $yz$ | $yz$ | $yzu,yzw$ | $yzuw$ |
| $xv$ | $xv$ | $xvt$ | |
| $zv$ | $zv$ | $zvt$ | |
| $yt$ | $yt$ | $yvt$ | |
| $uv$ | $uv$ | $yuv$ | |
| $vw$ | $vw$ | $yvw$ | |
| $wt$ | $wt$ | $xwt,zwt$ | $xzwt$ |
| $tu$ | $ut$ | $xut,zut$ | $xzut$ |

Each new pair uses an anchor or $U,W,T$, each triple uses $U,W,T$
in the sense of containing at least one, and each four-set uses $U$
or $W$. The $u_F$ bounds pay all these. Conversely, if both $xv,zv$
remain and $T$ is empty, $vt$ forces an impossible independent
outside transversal. With one removed use the matching argument with
the retained neighbour as $i$. The singleton result above is specific
to the $xv$ edit.

With free rows, give each site two points of each pool, all 56 distinct
and jointly independent. The greedy choice works on both signs since
all exterior edges there are bare. Each row hits all tops and nears.
This suffices for every triangle-free seven-site graph of independence
three, with $J$ induced.

Finally, in M §4 let $t=\lfloor n/1000\rfloor=\lfloor(C-34)/2000\rfloor$.
Before each new row fewer than $4t$ points per pool are used, so four
fresh points per pool can be chosen independently within the row by
the same degree bound. With $\ell\ge1$ new vertices selected, the old
boundary contributes at most three. Below or at $b-t-3$ exterior points
there is slack. Above it the classification in §2 applies. In the
top case $u_F\ge\max(10j,4\ell)$, which is at least $j+3\ell$
by splitting at $j=\ell$. In the link case $u_F\ge4\ell$ is unspent.
Each gives total at most $b+1$. This verifies M's constant without
using the stronger extension in the README.
