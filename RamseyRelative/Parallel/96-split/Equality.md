# A supported odd walk at every cover label

These are paper proofs on the actual domains of [79 §§1–2][79] and [79, Equality §§1–2][eq]. Use the notation of [the report](README.md). The record facts in §1 and the argument in §2 use minimality of the marked count. There is no secondary choice, signing assumption or separator assumption.

## 1. Tight loss nine

Fix a marked edge $xy$ of the original failure $G$. Write $Z=N_G(x)\cap N_G(y)$. For a $(C+1)$-set with no original bare pairs and all its triangles through $xy$, record its intersection with $Z$. Such a set necessarily contains a triangle. For $s=x,y$ write $t$ for the other endpoint, $B_s$ for the bare neighbours of $s$, and $D_s$ for the link at $s$ retaining opposite edges with a second witness in $G$. Put $\omega_s=|B_s|+\tau(D_s)$, with $\tau$ vertex cover number. A full hit meets all records.

At minimum marks, erasing $xy$ gives a new safe $(C+1)$-set, hence a record avoiding every tip with a thin spoke (a spoke in just one triangle). Any such thin spoke erased separately forces the singleton record of its tip. For any minimum full hit $H$ of size $h$, delete $x,y,B_x,B_y,H$, then minimum residual covers $F_s$ of $D_s$ on this common surviving domain. Call the resulting induced graph $R$.

Here **equality at nine** means
$$
 8=\Delta_2(C)=\omega_x+\omega_y+h-1.
$$
Merely exhibiting some return with loss nine need not give this last equality. For clarity we recall the deductions. Removing $s,B_s$ and a full minimum cover $A_s$ gives intrinsic cap at most $C-1$ by returning $s$. A selected link edge would still have its second witness. Thus $\omega_s\ge\Delta(C)\ge4$. Since $h\ge1$, equality forces both costs four and $H=\{z\}$ for a compulsory tip $z$. No tip has a thin spoke by the two records above. In particular $tz\in D_s$.

Every full cover loses at least one point on restriction since both ends of $tz$ disappear. An intrinsic $(C-1)$-set in $R$ could add $x,y$ without any bare pair or triangle through just one endpoint, giving a record missing $z$. Hence $S(R)\le q=C-2$. Since $B_x,B_y$ are disjoint, the cost is at most $2+|B_x|+|B_y|+1+\sum_s(\tau(D_s)-1)=9$. Smaller-cap comparison forces equality. Thus for **every** choice of the minimum residual covers,
$$
 |F_s|=\tau(D_s)-1,\quad F_x\cap F_y=\varnothing,\quad |R|=M(q).
$$
Every full minimum $A_s$ loses exactly one point, either $t$ or $z$, and restricts to an admissible $F_s$. These conclusions use only counting and the indicated record facts once supplied.

## 2. Localizing the thick-link obstruction

**Lemma.** Under minimum marks the component of $z$ in $D_s-t$ is nonbipartite. Thus $|B_s|\le1$ and $|F_s|\ge2$. If a full minimum $A_s$ contains $t$, then $B_s=\varnothing$ and $|F_s|=3$.

**Proof.** Suppose this component bipartite. Assign positive sign to $st$, and colour the spokes from $s$ to the component by its bipartition with $sz$ negative. For each touched triangle $suv$ avoiding $t$, a thick opposite edge $uv$ already has opposite spoke signs by the component definition. For a thin opposite edge, if needed give it a sign opposite to an assigned spoke so both signs occur. Its unique triangle makes this consistent. Leave all other edges unassigned.

Erase all positive edges. Every negative edge is now bare, since each incident triangle either split or contained $st$. The marked count strictly drops with $st$. Every original triangle destroyed away from $st$ has a surviving negative pair. A newly safe $(C+1)$-set, forced by minimum marks, therefore has no original bare pair and all its original triangles contain $st$. It must contain $s,t$ and misses $z$ since $sz$ is now bare. This contradicts the hit. A triangle-free graph with an odd cycle needs at least three cover vertices. A full cover containing $t$ must spend three more away from $t$, proving the assertions.

If $B_s\ne\varnothing$, every minimum $A_s$ avoids $t$ and contains all of $Z$ because all tip spokes are thick. Thus $|Z|\le2$, since three independent tips filling a cover of size three would give a bipartite graph. When $|Z|\ge2$ at least one side admits an endpoint-containing cover, else both restrictions overlap on $Z-\{z\}$. When $|Z|\ge3$ both bare sets are empty. These are necessary conditions only.

## 3. Making a prescribed set of spokes bare

**Row lemma with erasures.** Let $J$ be an induced old graph in $G$, $v$ outside, $A=N_G(v)\cap J$. Form $D$ on $A$ with edges of $J[A]$ having a witness inside $J$. For $U\subseteq A$, suppose no odd walk of $D$ starts and ends in $U$, allowing identical ends. Then one can add a copy of $v$ with all spokes to $U$ bare, so every safe selection using it restores $v$ in $G[J+v]$. An old selection is safe in $G$, though its size need not be bounded by $S(J)$.

**Proof.** Every component meeting $U$ is bipartite with $U$ on one shore, by path parity (a reachable odd cycle gives an odd detour). Let $I$ be the union of these shores. Omit the opposite shores from the copy's row, taking all other members of $A$. Erase all edges of $J[A]$ incident with $I$ that have no witness in $J$. Keep the other edges. Each erased edge was bare in $J$, marked in $G$ via $v$, and no old triangle was destroyed. No member of $I$ sees another row member after erasure. The new graph is $K_4$-free because its row lies in $N_G(v)$.

All selected old pairs that are edges in $G$ have a witness in $J$ or $v$, including erased pairs. No selected old triangle was lost. A bare spoke of $G[J+v]$ is isolated in the full link and was retained. For a triangle through $v$ an erased edge is blocked by $I$. A retained edge supported in $J$ either has both ends copied or meets $I$. A remaining edge without old support is bare unless both endpoints were copied. This proves restoration. All these tests use the new markings.

**Consequence for every deleted cover point.** Fix the same $R$ of §1. For each $s$ and each $d\in F_s$ take
$$
 A_d=N_G(d)\cap R,\quad U_d=A_d\cap N_G(s),\qquad
 D(d)=\{uv\in E(R[A_d]):N_R(u)\cap N_R(v)\ne\varnothing\}.
$$
Then **there is an odd walk in $D(d)$ between two members of $U_d$**, possibly the same member. Its length is at least three since $U_d$ is independent by $K_4$ exclusion. In particular $R$ cannot be triangle-free.

Indeed otherwise apply the row lemma on $J=R,v=d,U=U_d$. Its order $M(q)+1$ forces a safe $(q+1)$-set by comparison at $q$. If it avoids the site, all chosen old edges in $G$ have support in $R$ or at $d$. Thus they cannot be link edges through $x$ or $y$, by the covers $F_x,F_y$. Adding both endpoints gives a record missing $z$. If it uses the site, restore $d$. There are no bare conflicts with $x,y$ since $d$ survived the initial bare deletions. A triangle through $s,d$ with one old point is blocked by the prescribed bare spokes. A triangle through $t,d$ with one old point would use an edge supported in $R+d$ by restoration, hence an edge of $D_t$ missed by $F_t$ since $d\notin F_t$. Triangles through just one of $x,y$ and two old points are excluded as before. Again the resulting $C+1$ points give a missed record. This proves the consequence, even when the walks at different labels share old points.

## 4. Supported pentagons under endpoint-containing covers

Suppose $A_x=\{y\}\cup F_x$ is a full minimum cover, and keep any compatible $F_y$. Put
$$
 J=G-(\{x\}\cup B_x\cup A_x)
   =G[R\cup B_y\cup F_y\cup\{z\}].
$$
Its order is $n-5=M(C-1)$ since $\Delta(C)=4$. In the link at $y$ on $J$, **the component of $z$ using edges with a witness in $J$ is nonbipartite**.

Otherwise apply §3 with $v=y,U=\{z\}$. Any safe selection's old part can take $x$ in $G$. There is no bare contact, and every original selected old pair that is an edge has a witness in $J$ or at $y$, so an opposite pair for $x$ would contradict $A_x$. The edited order forces an intrinsic $C$-set by comparison at $C-1$. Without the site it could take $x$, impossible. With the site it restores $y$ and misses $z$. Adding $x$ gives a record missing $z$, again impossible.

If also $A_y=\{x\}\cup F_y$ is full minimum, $|F_y|=3$ by §2. These three points cover the supported link just obtained. It is triangle-free, so every simple odd cycle has length five and uses all three cover points. The two other cycle points are independent. With a suitable ordering the cycle is $a,b,u,c,v,a$ with $F_y=\{a,b,c\}$ inducing just $ab$, and $u,v\in R\cup\{z\}$. Each of its five edges has a witness **inside $R$**, since any witness in $J$ adjacent to $y$ would give a $K_4$, and $B_y$ is empty. The same conclusion holds on the other side **for this same $R$**. The cycle need not pass through $z$, and witnesses need not be distinct. Without the second full cover the nonbipartite conclusion still holds, but $\{z\}\cup F_y$ may use four points.

These obstructions concern actual link supports. They supply neither a signing of $R$ nor the disjoint subrows on a triple required to complete the comparison.

[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[eq]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Equality.md
