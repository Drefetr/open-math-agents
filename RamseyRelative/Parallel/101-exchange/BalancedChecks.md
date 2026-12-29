# Balanced-row controls and replay

The follow-up builds on [the initial 101 commit](https://github.com/Drefetr/open-math-agents/commit/0228b1c81439e53731ed66bae67b60335dc944fa) on the same branch. Both that head and the [94 pin](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba) matched the refresh. See also [79's earlier analysis of equality](https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Equality.md). The proofs of [Balanced.md](Balanced.md) are independent of the controls.

## Three spanning examples

These examples isolate the difference between the tip records, the induced lift after the two covers and the cost of a return. They have orders below $2C$, so have triangle-free comparisons by restricting disjoint edges. No optimization at first-failure order is asserted.

In all three take the triangles $xyz,xyw,yab,rab$. Use independent guards and a set $P$ inducing disjoint pairs, one pair per guard. Join every guard to $r$ and every vertex of $P$. Give $u$ contacts $x,z,w$, give $v$ contacts $y,z,w,a$, and give $s,t$ contacts $b,a$ respectively. All extra contacts are specified below.

* At orders 23 and 26 the guards are $u,v,s,t$. Join $s,t$ also to $z$. Add a set $P'$ inducing two pairs at order 23 or three pairs at order 26. Join $w,s,t$ to all of $P'$. At order 26 add one point $i$ with neighbours $a,v,u$ and all of $P'$.
* At order 27 add two guards $S,T$ (six guards total), contacting $b,a$ respectively besides their prescribed $r,P$ contacts. Add $zS,zT,ws,wt$ and the path $z,\ell,k,w$. Join $\ell$ to $s,t$ and one vertex of the first pair of $P$. Join $k$ to $S,T$ and one vertex of the second pair of $P$. There is no $P'$.

The script checks that these are $K_4$-free, have connected spanning marked graphs and diameter two, and that the only far pairs after erasing $xy$ are $xa,xb$. In all cases $D_x$ consists of $yz,yw$ and $D_y$ of $xz,xw,ab,av$. The covers are uniquely $\{y\}$ and $\{x,a\}$. No endpoint has bare contacts, and $L$ is empty.

**Complete families.** On the first two hosts, the guards and $P$ give at most eight points by disjoint triangles. The $P'$ group together with $w$ and the optional $i$ contributes at most $|P'|$, with equality only by taking $P'$ alone, since either extra point permits only one per pair. Together with the two triangles $xyz,rab$ the original bounds are $C=16,18$. After erasure an excess forces $x,y,z$, excluding $u,v$ by triangles and $s,t$ by the bare contacts to $z$. The remaining choices are all of $P,P'$, and $r$ with just one of $a,b$ since $yab$ is a triangle.

At 27 the guards and $P$ give at most twelve and $rab$ at most two. The four-point bare path supplies at most two. In the original graph taking both endpoints $x,y$ excludes $z,w$ and leaves at most one on the path, so $C=17$ suffices. After erasure an excess forces $x,y$ and exactly one of $\{z,w\},\{z,k\},\{w,\ell\}$. This excludes $u,v$ by triangles. Using any other guard would then give at most four guards and six vertices of $P$, so one takes all of $P$. The choices on $rab$ are as before.

All displayed choices work, with $x$ removed to attain the original caps. The respective witness counts are two, two and six. Each record persists after installing either single contact and even after applying both covers. On $Q=V\setminus\{x,y,a\}$ exactly the projections choosing $b$ survive intrinsically. In particular $br$ still has support $s$. At 27 their transversal number **remains two**. Removing $b$ costs only one. Restoring $a$ and deleting $r$ instead eliminates the last cost as well.

**Two different ways to save the last unit.** At 23 and 27, $\Gamma_a$ has just $br,vr$ so the exchange $a\mapsto r$ works. At 26 the extra edge $vi$ gives a two-edge matching with $br$. The single-support exchange fails, but in $Q$ every triangle at $br$ has a thin side at $b$ other than $br$. Erasing those thin sides makes $br$ bare and eliminates every lift. The code also checks protected peeling on the domain with $a$ restored and a minimum tip hit removed.

## Verification scope

[balanced.py](balanced.py) recomputes all intrinsic families used here twice. The first search adds vertices testing common neighbours of selected edges. The second explicitly builds forbidden pairs and triples and branches by dropping one vertex of a violated constraint, enumerating all target-size subsets of any surviving larger set. The cover, distance, connectivity, signed edits and support checks are direct. The last test enumerates two simultaneous blocks $K_2$ and $K_{2,2}$ on opposite rows, both perfect matchings of the second block, repeated support labels, optional extra contacts, restored subsets and covers. It checks (13) on all surviving assignments of the indicated form.

[Balanced101.lean](Balanced101.lean) proves two conditional lemmas in Lean core. The declaration `preserve_record` retains the same exterior by choosing a shore missed by an independent insertion. The declaration `whole_shores` proves (13) for a touched block from the two possible traces, restoration and deletion tests and both directions of the supported matching. Building these data on the original graph, the order inequalities and the signing argument remain paper proofs. Lean 4.33.1 compiled with warnings as errors. Both declarations reported no axiom dependencies and passed ordinary and fresh replay.

~~~bash
set -eu
p=RamseyRelative/Parallel/101-exchange
python3 -B "$p/balanced.py"
work=$(mktemp -d)
cp "$p/Balanced101.lean" "$work/"
(
  cd "$work"
  lean -DwarningAsError=true -o Balanced101.olean Balanced101.lean
  LEAN_PATH=. leanchecker -v Balanced101
  LEAN_PATH=. leanchecker --fresh -v Balanced101
)
~~~

Expected finite output follows. The final column counts lifts on the fixed cover domain after the protected contact edit.

~~~text
order cap witnesses lifts tip-cost mixed-cost lifts-after-peel
23 16 2 1 1 1 0
26 18 2 1 1 2 0
27 17 6 3 2 1 0
surviving mixed-cover assignments 948
~~~

For the complete branch diff, expect two successive commits above the pin and eleven additions in the assigned directory.

~~~bash
base=87c8681278f2e15bf684953322c1deff75651eba
git fetch --no-tags origin refs/heads/research/rr-101-exchange
git log --format='%H %P' "$base..FETCH_HEAD"
git diff --check "$base" FETCH_HEAD
git diff --name-status "$base" FETCH_HEAD
~~~
