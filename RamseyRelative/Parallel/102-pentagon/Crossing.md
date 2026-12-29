# 102 supplement · Crossing transversals and simultaneous tip records

**One deletion is impossible even without anticompleteness.** The proof uses the previous Ramsey floor and a moving deletion that forces a new support outside the selected set. More generally, in the weak-link setting of [102, §§1–2](README.md), let $L=P_2\cup P_3$. Then

$$
                 |L|-\rho(L)\ \ge\ M(C)-6C+21 .                  \tag{6}
$$

Six additional triangle-free witnesses give the following consequences. The same lower bounds hold for the size of a matching of edges joining the **exclusive** exterior sets, chosen from actual conflicts.

| First failing cap | Minimum crossing transversal |
|---|---:|
| $C=12$ | 7 |
| $C=13$ | 6 |
| $14\le C\le15$ | 8 |
| $C\ge16$ | 9 |

**The six-label link is excluded at every $C\ge111$**, and at $78,80,81,82,83,100,101,102$, regardless of the crossing size. The proof of (6) and the one-deletion exclusion do not depend on the six new examples. The general weak-link case with large crossing transversals at the remaining caps is open.

## 1. The domain and the two projections

Take a finite simple $K_4$-free graph $G$ of safe cap at most $C$, at the least failing cap and order $M(C)+1$, minimizing marked count and then **maximizing** bare count. Here $M(C)=R(3,C+1)-1$. Marked edges lie in triangles. Safety avoids bare edges and triangles. The maximum-bare choice supplies distance at most two. Assume the [53, §1][53] link at $s$. Its neighbours are $b$ by a bare edge, and the six marked labels $0,\ldots,5$. The labels induce

$$
              \mathcal E=\{01,12,23,34,40,05\}
$$

and also $25$ just when $I=1$. Every edge of $\mathcal E$ is thick (at least two witnesses), while $25$ when present has only $s$ as witness. The point $b$ misses all labels. We assume neither anticompleteness nor a singleton common neighbourhood.

Put $P=V(G)\setminus N[s]$, $P_a=P\cap N(a)$, $p=C-1$, $d_2=1,d_3=4$. We have $C\ge12$ by [94, §1][94] and $|P|=M(p)-3$ by [102, §1](README.md). Write $W_{ab}=P_a\cap P_b$ for $ab\in\mathcal E$. All these sets are nonempty. We use

$$
       W_0=W_{01}\cup W_{04}\cup W_{05},\qquad
       W_i=W_{i d_i}\quad(i=2,3).
$$

**Simultaneous record lemma.** Choose labels $J\subseteq\{0,\ldots,5\}$ and $Y\subseteq P$ with $|J|-|Y|\ge4$. In
$$
                    Q=G[(P\setminus Y)\cup J]
$$
take **any** intrinsic safe $C$-set $U$. One exists since $|Q|\ge M(p)+1$. Let $E$ be all label edges induced by $U$. Then

* $E$ is a nonempty subset of $\mathcal E$. Every $ab\in E$ has a witness in $W_{ab}\setminus(Y\cup U)$.
* If the graph of $E$ on its nonisolated labels has shores $A,B$ of a bipartition, the single set $U+s$ gives a joint record in the sense of [79, §3][79] with centres $\{s\}\cup A$ and tips **exactly** $B$, and simultaneously the reverse record with centres $\{s\}\cup B$ and tips $A$.

**Proof.** Safety lifts to $G$ on $U$. The only possible obstructions on adding $s$ are triangles on selected label edges. At least one occurs by the cap. The edge $25$ cannot occur, since it would be bare in $Q$. Every selected label edge must have a witness in $Q$ to avoid a bare pair, outside $U$ to avoid a triangle. The labels themselves are triangle-free. This proves the first assertion.

The centres in each orientation are safe, since the shore is independent and every spoke at $s$ to a label is marked. The set $U+s$ has size $C+1$ and no original bare pair. Its triangles are precisely $sab$ for $ab\in E$. They all contain two centres, and the remaining endpoints run through exactly the opposite shore. This is the full simultaneous record rule. A witness outside $U$ certifying an edge in $Q$ need not itself be a tip in the record. No individual erasure hits are combined.

In particular, for $|W_0|\le2$ take all six labels and $Y\supseteq W_0$ of size at most two. Now $E$ lies on the path $1,2,3,4$, so the bipartition is automatic. If $W_0=\{w\}$, **any specified crossing point** $q\in L$ can be removed at the same time by taking $Y=\{w,q\}$, including when $q=w$. An edge whose whole support was removed cannot occur in either projection.

## 2. What a crossing transversal pays

Let $X\subseteq L$ hit all ambient bare pairs and triangles of $L$. Put $D=L\setminus X$ and $d=|X|$. Thus the minimum $d$ is $|L|-\rho(L)$. Write $u_i=1$ when $d_i$ cannot join $D$ in ambient safety, and zero otherwise. Put

$$
 \begin{gathered}
 h_i=|P_{d_i}\cap L|,\quad u=u_2+u_3,\quad h=h_2+h_3,\quad
 r=|(P_1\cap P_4)\setminus L|,\\
 Y_a=P_a\setminus(L\cup P_1\cup P_4)\quad (a=0,5),\qquad
 t=|Y_0\cap Y_5|,\qquad e=C-5-|Y_0|,\\
 m=|W_0|,\qquad w_* = |W_2|+|W_3|.
 \end{gathered}
$$

The estimates of [102, §2](README.md) with the exact slack of $Y_0$ retained give
$$
 M(C)+20+(h-2-u)+r+t+e\ \le\ 6C+d .                             \tag{7}
$$
Indeed $|L|\le C+d+u-3$, the remaining mate rows cover at most $2C-6-h-r$, the next two rows at most $2C-10-t-e$, and the remaining bare-neighbour row at most $C-6$. Add $|N[s]|=8$. All row estimates use ambient safety in $G$. In particular $e\ge0$.

Two refinements are useful.

1. $h_i\ge |W_i|+u_i$. All points of $W_i$ have marked spokes to $d_i$ and form an independent set by $K_4$ exclusion at $i d_i$. If those are all its contacts in $L$, the mate can join $D$. This counts a mate witness even if $X$ contains it.
2. $1\le m\le1+e+t$. There are at most $C-4$ exterior contacts at $0$ since it already sees $s,1,4,5$. Outside $Y_0$ this allows at most $1+e$ points. Inside $Y_0$ a witness for an edge at $0$ must see $5$, hence lies in $Y_0\cap Y_5$.

**The strict step.** Suppose $m=1$ and $r=0$. The sole point $w$ of $W_0$ sees all of $0,1,4,5$. Because it sees both mates and $r=0$, it belongs to $L$. For every $i$ with $w\in P_i$ use
$$
                  J_i=\{0,1,4,5,i\},\qquad Y=\{w\}.
$$
The graph has order exactly $M(p)+1$. All three edges at $0$ have lost every witness, and $25$ when present has also lost its witness. By §1 the only possible selected label edge is $i d_i$, and it must occur. This gives a private record at $s,i$ with sole tip $d_i$. It is genuine in [79, §1][79] because both opposite spokes $s d_i,i d_i$ are thick. In particular $i d_i$ has a **surviving witness outside the selected set** in $P\setminus\{w\}$. Before deletion $w$ was also a witness in $P$. Thus $|W_i|\ge2$ on every such side and $w_*\ge3$.

Combining these facts gives
$$
 d\ \ge\ M(C)-6C+20+
             \max\{1,\ (m-1)+(w_*-2)+r\}.                      \tag{8}
$$
Indeed (7) pays the sum inside the maximum. This sum can vanish only when $m=1,r=0,w_*=2$, contrary to the strict step. This proves (6).

### The single crossing point explicitly

If $X=\{q\}$, the old floor $M(C)\ge6C-19$ makes every slack in (7) zero. In particular $m=1,r=0,w_*=2$. Write $W_0=\{w\}$ and pick $i$ seen by $w$, so $W_i=\{w\}$. Removing $\{w,q\}$ with all six labels retained gives the simultaneous records of §1 on one exterior. They are confined to the two edges $23,j d_j$ with $j\ne i$. Both edges, if present, share $j$. Thus one projection has centres $s,j$ and the other has centres $s$ and the actual nonempty subset of $\{i,d_j\}$ occurring as tips. In particular an attempted joint hit must account for the possibility of **both** tips. If $q$ also removed the last support of $j d_j$ or $w$ saw both inner labels, the only possibility is $23$ with a fresh exterior witness.

The complementary test $J_i$ excludes $j$ instead. If $q\ne w$ it restores $q$ to keep order $M(p)+1$. Even with that possible witness restored, the sole support of $i d_i$ was $w$, which stays absent. This contradicts the private record forced by the strict step. The argument does not assume a particular selection persists between the two graphs.

### An exact hit consequence

More generally, if $|W_0\cup W_2\cup W_3|\le2$, delete that union with all six labels retained. Both projections now certify the private middle triangle $s23$ on the same set, and $W_{23}$ has a witness outside the union. Also $J=\{1,4,5,i\}$ with no deletion gives a private $s i d_i$ record for each $i$. At $I=1$ erasing the thin edge $25$ reduces marks, so minimum marks force a new safe $(C+1)$-set. Its only original triangle is $s25$. Hence the full single-edge hit numbers of [79] are exactly $2+I$ at $s2$ and $2$ at $s3$. Each possible tip has its own singleton record. This last inference uses minimum marks for the thin erasure, without changing the secondary optimization.

## 3. A stronger floor from six positive witnesses

On $\mathbb Z/n\mathbb Z$ join points whose difference is a listed step or its negative. These are lower bounds on $M(k)$, with no claim of optimality.

| $k$ | $n$ | Steps | Edges |
|---:|---:|---|---:|
| 14 | 71 | 4, 9, 14, 15, 16, 33, 35 | 497 |
| 15 | 77 | 2, 11, 16, 17, 21, 24, 31 | 539 |
| 16 | 85 | 1, 7, 17, 19, 23, 32, 35, 37 | 680 |
| 17 | 90 | 6, 8, 9, 27, 28, 38, 40, 45 | 675 |
| 18 | 98 | 1, 8, 14, 18, 25, 29, 31, 34, 41 | 882 |
| 20 | 115 | 12, 14, 18, 19, 22, 29, 45, 49, 53, 55 | 1,150 |

**Verification of these finite inputs.** [crossing.py](crossing.py) checks each graph twice with separate edge constructions and search procedures. Only the displayed witnesses and these exhaustive checks enter the bounds. Discovery used a temporary search over symmetric step sets. No failure to find a graph enters the proof.

* The first procedure inserts both ends of each undirected step, checks triangle freedom by common neighbours and translates an independent $(k+1)$-set to contain zero. It asks for $k$ further vertices outside the closed neighbourhood of zero. In any remaining domain take a minimum-degree vertex $v$. A selection using at most one neighbour of $v$ can include $v$ by exchange or insertion. Otherwise branch on its first selected neighbour in the fixed order and any later selected neighbour, dropping earlier neighbours and the two closed neighbourhoods. These branches cover every possibility. A nonempty independent set misses at least the minimum degree in the current domain, by considering a selected vertex. This justifies the size cut.
* The second procedure checks that the signed steps are sum-free modulo $n$. Choose the shortest clockwise gap $g$ in a cyclically ordered independent $(k+1)$-set. It is at most $\lfloor n/(k+1)\rfloor$. Translate its ends to $0,g$ and forbid every shorter circular distance in addition to the graph edges. This retains the putative set. On the remaining candidates greedily partition into cliques of the enlarged prohibition graph. A set needing $a$ vertices must use a point from block $a$ or later. Branch in reverse order on its last such point, excluding all later points and all its prohibited neighbours. The loop tests every allowed gap and needs $k-1$ further points in each branch.

Both procedures find no independent $(k+1)$-set in any of the six graphs. The following are recursion call counts for reproducibility.

| $k$ | Vertex | Gap |
|---:|---:|---:|
| 14 | 5,239 | 2,659 |
| 15 | 15,783 | 3,137 |
| 16 | 11,098 | 5,125 |
| 17 | 48,098 | 21,997 |
| 18 | 37,240 | 9,391 |
| 20 | 173,174 | 66,206 |

**Passing to all ranks.** Use the ordinary merge of [94, §3][94] and the lower bounds $2,13,17,22,27,58,63$ at $1,4,5,6,7,12,13$ from [93, §5][93] and [94's verification][checks]. Merge $1+18$ for 19. Use the four-point step from 20 through 23. For ranks 24–27 merge 20 with 4 through 7. For ranks 28–31 use $14+14,14+15,14+16,15+16$.

| Rank | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 85 | 90 | 98 | 102 | 115 | 119 | 123 | 127 |

| Rank | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 133 | 138 | 144 | 150 | 157 | 163 | 171 | 178 |

Each entry is at least $6C-12$. For $C\ge32$ the ordinary merge with rank 16 gains $85+17=102$ over $C-16$, which suffices for induction. Substitution in (6), using the individual bounds at 12–15, gives the opening table. The full numerical expression (8) should be used when stronger inputs are available.

## 4. A matching and an upper limit on the first failing cap

For each bare edge or triangle in $L$ choose one edge joining $P_2\setminus P_3$ to $P_3\setminus P_2$. Such an edge exists since each $P_i$ is safe. Form the bipartite graph of chosen edges. Every vertex cover hits every original conflict, so by König's theorem the bipartite graph contains a matching of size at least $|L|-\rho(L)$. This holds for **every** choice of representative edges. The matched endpoint pairs are disjoint. Third vertices of the corresponding triangles may coincide. In particular, at two fives with a singleton $Z$ each exclusive exterior has just four marked contacts to its inner label, so each side needs at least two bare contacts, and at least five for $C\ge16$.

Write $z_*=|P_2\cap P_3|=|W_{23}|\ge1$. The entire exclusive row $P_2\setminus P_3$ is a transversal, also bounding the matching from above. Label 2 has $3+I$ neighbours in $N[s]$ and degree at most $C$. Thus
$$
 M(C)-6C+21 \ \le\ |L|-\rho(L)\ \le\ C-3-I-z_*,
 \qquad M(C)+24+I+z_*\le7C.                               \tag{9}
$$
In particular $M(C)\ge7C-24$ excludes this link. This criterion uses no hypothesis on $k_2,k_3$ or the type of crossing. If $M(C)=7C-25$ it instead forces $I=0$, $z_*=1$, full degrees at both 2 and 3 and a perfect matching in **every** representative graph. Indeed both exclusive rows are transversals of size at most $C-4$ in that case, and the lower bound is $C-4$.

There is a further simultaneous restriction at equality. Every top $D$ on $L$ has size $C-3$, since $|L|=2C-7$. In the proof of (7) the first row $|L|\le C+d+u-3$ has slack exactly $u$ for such a top. The strict step already charges at least one independently of this slack, exhausting the available unit in (7). Hence $u=0$ for **every** top. Thus $D+\{1,4,s\}$ is a maximum in $G$. Every point of $P\setminus(L\cup P_1\cup P_4)$ and also label 5 must be blocked by $D$ itself. Indeed an exterior point here misses all three added vertices. Label 5 sees just $s$ among them by a marked edge, and $s$ misses $D$. This applies simultaneously to $P_2$ and $P_3$, which are both tops on $L$.

**Uniform range.** Merging 20 with itself gives $M(40)\ge251$, then $M(80)\ge543$. For $t\ge31$ one has $M(t)\ge6t-8$. Use the entry 178 at 31, then merge 16 with $t-16$ for $t\ge32$, using $M(t-16)\ge6(t-16)-12$ from §3. For $31\le t\le70$ the merge with 80 gives
$$
 M(80+t)\ge 543+(6t-8)+t+1=7(80+t)-24 .
$$
This covers 111 through 150. Thereafter merge 40 with $C-40$ and gain at least $251+41=292>7\cdot40$. This proves the exclusion by induction.

The following extra applications of the same criterion are direct. Intermediate inputs at $38,41,42,60$ are $232,255,260,387$, by splits $18+20,1+40,21+21,20+40$ respectively.

| $C$ | 78 | 80 | 81 | 82 | 83 | 100 | 101 | 102 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Smaller summand | 38 | 40 | 40 | 40 | 41 | 40 | 21 | 42 |
| Lower bound | 522 | 543 | 547 | 552 | 557 | 679 | 684 | 690 |

At $C=20$ the example of order 115 already forces the equality restrictions of (9) if the configuration survives.

**For study 111.** One can now start with any such matching and the supports in (8). When testing a small deletion, use both projected records from exactly the same selected link. The first missing implication is a way to make a large crossing matching incompatible with the order and the supported record requirements. The matching need not consist of bare edges, and deleting one common third vertex could eliminate several of its triangles. No claim about the full weak-edge case or the unrestricted comparison follows without another argument.

## 5. Formal scope and reproduction

[Crossing102.lean](Crossing102.lean) imports [Weak102.lean](Weak102.lean). In `Erdos151.Weak102.Crossing`, `project` proves the safety, triangle and exact tip-set implications for one shore. Apply it twice for the two projections. `strict` proves the numerical strict step and (8) in additive form from the estimates, including the fresh-support implication. Its row count uses $n+e$ by adding $e$ back to the size of the last two label rows. `no_single` uses only the earlier Ramsey floor. `floor16` and `crossing_size` prove the induction and the uniform thresholds from the stated seed and merge hypotheses. The individual 12 bound uses the stronger 58 input directly. `high` proves the uniform range of the slope-seven bound. `cap_limit` gives (9)'s order inequality and $C\le110$ under the two additional cardinality hypotheses there. The host reductions, order existence, contact estimates and matching proof are on paper. The seed graph checks are independent finite computations. No solver or search result is imported as a Lean theorem.

The start of this supplement was `2bf9a8fbdafbee240ea82e684d9610d54a23b380` on `research/rr-102-pentagon`. The refresh still showed `87c8681278f2e15bf684953322c1deff75651eba` on `research/rr-94-synthesis`. No other Round 8 branch supplied input. From the published branch root with Python 3 and Lean 4.33.1 run

~~~bash
set -eu
base=87c8681278f2e15bf684953322c1deff75651eba
first=2bf9a8fbdafbee240ea82e684d9610d54a23b380
test "$(git show -s --format=%P HEAD)" = "$first"
test "$(git show -s --format=%P "$first")" = "$base"
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git diff "$base" HEAD
cd RamseyRelative/Parallel/102-pentagon
python3 -B crossing.py
out=$(mktemp -d)
lean -DwarningAsError=true -o "$out/Weak102.olean" Weak102.lean
LEAN_PATH="$out" lean -DwarningAsError=true -o "$out/Crossing102.olean" Crossing102.lean
(cd "$out" && export LEAN_PATH="$out" && leanchecker -v Weak102 && leanchecker -v Crossing102)
~~~

Both compilations and individual replays passed. All twelve axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

[53]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md
[94]: https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md
[checks]: https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Checks.md
