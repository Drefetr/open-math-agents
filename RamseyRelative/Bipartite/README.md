# Outside bipartite transversals and the seven-site repair

**The original anchors can fail on both shores of both signs,
even after every live route and every choice of good terminal
signing.** In the examples just one contact deletion at an anchor
unlocks the same seven sites with the other five rows free.

## Problem and quantifiers

Take the [one-bare alternating root](../Alternating/Split.md) in
the signed terminal graph of order $N$. Remove the root, its bare
neighbour and its four marked neighbours. On the common $N-6$
labels $P$, keep one signed graph $J$ induced, including its
nonedges. Put $b=C-1$. A top, near set and lower trace are
independent sets of $J$ of sizes $b,b-1,b-2=C-3$.

Use one shore's two original exterior rows $A,A'$ as anchors.
They are independent, hit the tops individually and hit the near
sets jointly. Write $Z=P-(A\cup A')$. A transversal outside
the anchors is a subset of $Z$ hitting every top of **all** of $J$.
An independent one already pays by the [private pivot](../Private/Pivot.md).
A bipartite one is a union of two independent sets.

In the [direct construction](../Private/Seven.md), the sites have
rows $A,Y,A',U,V,W,T$ in order $x,y,z,u,v,w,t$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. All rows are independent and adjacent
ones disjoint. Hence $Y,V$ lie in $Z$. They must jointly hit every
top since $yv$ is a nonedge. With $K=U\cup W$, the exact tests
beyond the anchors are as follows.

| Traces | Required hits |
| --- | --- |
| Top | Each of $Y\cup V,V\cup T,K,Y\cup U,Y\cup W$ |
| Near | Each of $K\cup A,K\cup A',K\cup Y$ |
| Lower | $K$ must hit every lower trace lying **entirely** in $Z$ |

A success has order $|P|+7=N+1$ at cap $C$.

## What is proved

1. [The prescribed rows can force any triangle-free graph](Example.md).
   For each nonempty triangle-free graph $F$, put $t$ independent
   copies of each vertex in a bag. Every outside transversal must
   meet **each** bag, and this suffices. On either sign and either
   shore every bag occurs as the entire outside projection of a top.
   Thus independent transversals exist exactly for edgeless $F$.
   Direct repair with the prescribed anchors works exactly for
   bipartite $F$. For $t\ge3$ the minimum projections of all three
   ranks are explicit.
2. [Live deletions and forced signings](Live.md) preserve these facts
   in connected noncolourable hosts. For $F=C_5$ the obstruction
   persists at arbitrary positive debt, minimum degree off the root
   and order-to-cap ratio. There is a separate construction restoring
   the full debt even with every old pair fixed. These hosts impose
   no first-counterexample minimality.
3. [The exact residual test](Selector.md) after choosing $Y,V,T,K$
   reduces to flipping the two colours in components of $J[K]$.
   A connected family of abstract exteriors passes the upper two
   ranks with a bipartite outside transversal, yet the lower rank
   defeats **every** pair of top-hitting anchors. Freeing one
   anchor repairs it. A host degree argument excludes this particular
   obstruction in the actual setting.
4. [Opposite witnesses](Support.md) give a bipartite transversal
   of every lower trace wholly in $Z$ from a marked private
   anchor contact. Simultaneous failure of even the bipartite
   top test forces a mixed-colour top witness or at least ten
   marked exterior contacts at each link vertex.
5. [A neighbourhood exchange](Exchange.md) supplies a uniform
   sufficient condition. A nonempty $X\subseteq Y$ pays for
   all ranks if removing the allowed row $U$ leaves
   $\alpha(J[N(X)-U])<|X|$ and the stated top conditions hold.
   A separate two-list criterion avoids all trace enumeration
   given the original anchor and matched rows. It works on a
   connected signed family with all four independent tests blocked.

## Remaining bridge

**Subsequent result.** [The component argument](../Components/README.md)
answers the first question below negatively with the original anchors.
The questions allowing changes to the anchors or site graph remain open.

It remains open whether actual signed hosts **having outside
bipartite transversals** on both shores of both signs always
pass the three-rank test on some orientation. The lower-rank
transversal can use labels forbidden by $V,T$ or fail to meet
a missed top in both parts. For fixed $Y,V,T$, the exact problem
is to choose $K$ and solve the component constraints in
[Selector §1](Selector.md#1-the-exact-residual-test).

The stronger general question permits changing the anchors or
the site graph. None of these examples excludes such a repair.
They also leave open the general Ramsey-relative bridge for a
whole series of deletions. No finite host-price inequality or
result about hosts containing K₄ is used or changed.

## Verification

Run the commands below at the repository root with Python 3.10+
and compare with [Checks.txt](Checks.txt). All five scripts use
the standard library. The local cycle enumeration is part of
the finite proof in Support. The general host construction,
sender argument and large-ratio proof are mathematical arguments.
The two small models in the final script are explicitly colourable.

```sh
for s in example_host selector support exchange live; do
  python3 -B "RamseyRelative/Bipartite/$s.py" || exit 1
done
```

[Exchange.lean](Exchange.lean) is an isolated uncompiled draft.
It uses the predicate interface in [Candidates.lean](../DegreeThree/Candidates.lean).
The theorem `exchange_bound` handles the strict rank gain for
each of the three permitted regions and `seven_bound` handles
the nine site edges and occupation counts. The host-to-row,
cardinality instantiation and graph assembly steps remain paper
proofs. There was no Lean executable in the workspace.

```sh
(
  set -e
  build=$(mktemp -d)
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  cd RamseyRelative/Bipartite
  LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lean Exchange.lean
)
```
