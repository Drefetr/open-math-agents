# 102 · Excluding the six-label weak link at every cap

**Result.** The prescribed link cannot occur in a minimum-marked, then maximum-bare, first failure. This includes both positions of the weak edge, all sizes of the common row and arbitrary crossings. At $C=20$ the putative equality $M(C)=7C-25$ gives two 17-point tops with a 16-edge perfect crossing matching. Section 1 excludes that configuration directly, for every $C$. Independently §§2–3 prove
$$
                    |G|+I\le 7C-26\le M(C)                         \tag{10}
$$
under the row hypotheses below. No assumption on the size of a crossing transversal is needed for (10).

## Setting

Use the finite simple $K_4$-free setting of [102](README.md) and [Crossing](Crossing.md). A marked edge has a triangle witness. A bare edge has none. A safe selection avoids bare edges and triangles. All row statements refer to the markings of $G$. A top of a domain is a safe subset attaining its ambient rank $\rho$. A point is blocked by a set if adjoining it violates safety. Every neighbourhood is safe by $K_4$ exclusion and the witness at its centre, so every degree is at most $C$ at safe cap $C$.

Use $M(r)=R(3,r+1)-1$ and a least failing cap $C\ge12$ as in [94, §1][94]. Take $n=|G|=M(C)+1$, minimizing the number of marked edges and then **maximizing** the number of bare edges. The latter gives distance at most two, since joining a nonadjacent pair with no common neighbour adds a bare edge without changing any marking or increasing the cap. Minimum marks is used in the inherited weak-link description [53, §1][53]. Once the link is given, the new arguments need no marked descent and use the secondary choice only for the distance bound. No signing deletion, separator or minimum-bare assumption enters.

The only neighbours of $s$ are a bare neighbour $b$ and six marked neighbours $K=\{0,1,2,3,4,5\}$. The point $b$ misses $K$. On $K$ the edges are
$$
                 F=\{01,12,23,34,40,05\}
$$
and additionally $25$ if $I=1$. Each edge in $F$ has a second witness besides $s$. At $I=0$ the weak edge is $s5$. At $I=1$ the weak edge is $25$, whose sole witness is $s$. The graph on $K$ is triangle-free in both cases.

Put $P=V(G)\setminus N[s]$, $P_i=P\cap N(i)$ and $L=P_2\cup P_3$. We use just the following order test from [53, §2][53]. Whenever $J\subseteq K$, $Y\subseteq P$, $|J|-|Y|\ge4$, the induced graph on $(P\setminus Y)\cup J$ has order at least $n-4>M(C-1)$ by the four-point step. By smaller-cap order comparison it has an intrinsic safe $C$-set. Its safety lifts to $G$. Adding $s$ must now create a triangle, so the set uses a label edge. In this induced graph any $25$ is bare. A selected label edge must belong to $F$ and have an exterior witness **still present and outside the selection**. This is also the support requirement of the two simultaneous projections in [Crossing, §1](Crossing.md), using [79, §3][79] on a bipartite selected link. The argument uses no persistence of a top under deletion.

## 1. The perfect matching and the compulsory blocker

This section assumes $M(C)=7C-25$. By [Crossing, (9) and §4](Crossing.md),
$$
 I=0,\quad P_2\cap P_3=\{z\},\quad |P_2|=|P_3|=\rho(L)=C-3 .
$$
In particular $A_i^\circ=P_i\setminus\{z\}$, $i=2,3$, are the **exterior** exclusive rows here. They omit the mate labels in the larger rows of 81. Every bare edge or triangle of $L$ contains a crossing edge from $A_2^\circ$ to $A_3^\circ$, since each $P_i$ is safe. Choose one such edge per conflict. Every vertex cover in this bipartite graph hits all conflicts and thus has size at least $|L|-\rho(L)=C-4$. By König's theorem every choice gives a perfect matching. Its triangles may share third vertices.

Write $d_2=1,d_3=4$, $h_i=|P_{d_i}\cap L|$, $r=|(P_1\cap P_4)\setminus L|$,
$$
 Y_a=P_a\setminus(L\cup P_1\cup P_4)\quad(a=0,5),\qquad
 t=|Y_0\cap Y_5|,\quad e=C-5-|Y_0|.
$$
Here $h_i\ge1$ by thickness. Both $Y_a$ have size at most $C-5$, since either can take the other five labels by the neighbourhood argument of [102, §2](README.md). The row partition there gives
$$
             h_2+h_3+r+t+e\le3.                                 \tag{11}
$$
Indeed the contributions outside $N[s]$ are $2C-7$ for $L$, at most $2C-6-h_2-h_3-r$ for the mates outside $L$, $2C-10-t-e$ for the union of the $Y_a$, and $C-6$ for the rest. Add eight and compare with $7C-24$.

**The mate rows are disjoint outside $L$ and each has just one contact inside.** If $h_2+h_3=3$ or $r=1$, then $e=t=0$. The degree of 0 leaves at most one contact outside $Y_0$ in $P$. Since $t=0$, the three pairs $01,04,05$ must all use the same unique exterior witness $w$ there. In fact $w\in L$. Otherwise $P_0\setminus L$ has at least $C-4$ points and can take $1,2,3,4,5$. Its union with $1,4,5$ lies in $N(0)$, the five labels lie in $N(s)$ and $2,3$ miss the exterior row.

For each $i$ seeing $w$, test $J=\{0,1,4,5,i\}$ and $Y=\{w\}$. Only $i d_i$ can still be the required edge. Thus $P_i\cap P_{d_i}$ has a witness other than $w$. On any side missing $w$, thickness supplies a witness distinct from $w$ anyway. Both mates see $w$, giving $h_2,h_3\ge2$, impossible. The same reasoning excludes $e=t=0$ in all cases. Therefore $h_2=h_3=1$, $r=0$ and $e+t=1$. All row bounds in (11) are equalities. In particular
$$
          |P_{d_i}\setminus L|=C-4,\qquad |Y_5|=C-5 .
$$

**One common blocker on every top.** For any top $D$ of $L$, the set $D+\{1,4,s\}$ is safe and has size $C$. Indeed each mate has only its single marked contact in $L$. Thus 5 is blocked by $D$ itself. Its only edge to the three added points is the marked edge $s5$, and $s$ misses $D$.

Each of the two disjoint rows $P_{d_i}\setminus L$ needs a contact to 5. If it missed 5 it could take all labels except $d_i$, exceeding $C$. In that case the only possible contact from this row to a selected label is to 0, and the row together with 0 lies in $N(d_i)$. Along with $Y_5,s,0$, these two contacts use $C-1$ neighbours of 5. Only one slot remains to block **both** matched shores completed by $z$, namely $P_2$ and $P_3$. Consequently $P_5\cap L=\{z\}$, $5z$ is bare and $d_G(5)=C$. Every top of $L$ must contain $z$.

This forces the perfect matching to survive **even after discarding all conflicts through $z$**. In ambient markings $\rho(L\setminus\{z\})=C-4$, since there is no top avoiding $z$ and either exclusive shore attains this size. The same vertex-cover proof works for any representatives of the remaining conflicts. Each shore now gives a common selection with $1,4,s,5$ in place of $z,1,4,s$. The only possible obstruction at 5 has been removed. No edge is reclassified in this calculation on ambient subsets.

Finally $N(5)\cap N(2)=\{s,z\}$. Both contacts are marked at 2, via 1 and 3 respectively, and $s,z$ are nonadjacent. Thus $N(5)+2$ is safe of size $C+1$. This contradiction excludes equality. It uses the two actual shore tops and the same blocker for all other tops. It needs neither an exchange path between them nor disjointness of the triangles represented by matched edges.

## 2. A reusable order bound from all six rows

**Lemma.** Suppose the specified link occurs at safe cap $C$ in a $K_4$-free graph, every point of $P$ sees a neighbour of $s$, and at least three distinct points of $P$ witness edges of $F$. Then
$$
                            n+26+I\le7C.                           \tag{12}
$$
Each thick pair must have an exterior witness and the union of the six witness sets must have size at least three. At a first failure the distance bound supplies the first condition. For the second, otherwise take all six labels in the order test and delete all the exterior witnesses, at most two points. No required edge survives. This is the only use of smaller-cap comparison for the lemma's application.

**Two counts per label.** For $x\in P$ let $T_x=N(x)\cap K$. Put $R=\{x\in P:T_x=\varnothing\}$ and $U=P\setminus R$. All of $R$ sees $b$ and misses $K$. Hence $R\cup K$ is safe and
$$
                       |R|=C-6-v,\qquad v\ge0 .
$$
For each $i\in K$ retain the following part of its row
$$
            Q_i=\{x\in P_i:T_x\setminus\{i\}\subseteq N(i)\}.
$$
Then $Q_i\cup(K\setminus\{i\})$ is safe. A conflict using points from both parts would be in $N(i)$, since every participating label adjacent to a row point sees $i$. The labels alone are safe in $N(s)$. Define $\ell=\sum_{i\in K}(C-5-|Q_i|)\ge0$. Summing also the degree bounds, which spend six edges to $s$ and $2(6+I)$ incidences within $K$, gives
$$
        \sum_i |Q_i|=6C-30-\ell,\qquad
        \sum_i |P_i|\le6C-18-2I .                                \tag{13}
$$

**The contribution of a shared point.** For a nonempty $T=T_x$ write $g(T)$ for the number of labels in $T$ adjacent to all other members of $T$, and $h(T)$ for the number of edges of $F$ in $T$. If $I=1$ then $T$ cannot contain both 2 and 5. Thus the calculations use only $F$ in either case. Let $a(T)=1$ if $T$ consists exactly of the ends of one edge, and zero otherwise. Set $a=\sum_{x\in U} a(T_x)$. An exterior point belongs to exactly $g(T)$ of the rows $Q_i$. It can belong to two only when $a(T)=1$, by triangle freedom on the labels.

The elementary inequality we need is
$$
      2\big(|T|+g(T)-2-a(T)\big)\ \ge\
                     h(T)+{\bf1}_{h(T)>0}.                        \tag{14}
$$
A singleton has $g=1$. For two points an edge has $g=2$ and a nonedge has $g=0$. For three points there are at most two edges, and at two the middle point contributes to $g$. For four points there are at most three edges since $F$ has girth five. For five or six points there are at most five or six edges respectively. These cases prove (14).

By thickness $\sum h(T_x)\ge6$, and at least three summands are positive. Rounding the resulting half-integer up gives
$$
        \sum_i (|P_i|+|Q_i|) \ \ge\ 2|U|+a+5 .                   \tag{15}
$$

**The bare neighbour must also fit.** We claim
$$
                          \ell+a+2v\ge2 .                          \tag{16}
$$
Suppose otherwise. Then $v=0$ and $\ell+a\le1$. Write $B=N(b)\cap U$. Its size is at most five since $b$ already sees $s$ and $C-6$ points of $R$. At least $6-\ell$ rows $Q_i$ have size $C-5$. Each such row must meet $B$, since $b$ misses every label and otherwise joins its safe $C$-set. Counting incidences $p$ between these full rows and $B$ gives
$$
                    6-\ell\le p\le |B|+a\le5+a\le6-\ell .
$$
Thus $|B|=5$, every full row has a single contact to $b$ and every member of $B$ belongs to a full row. For the last implication, even one unused point would give $p\le|B|-1+a$. Every edge from $b$ to $B$ must be bare. Indeed if the sole contact in a full row had a marked spoke then $b$ could join the corresponding $C$-set.

Now $N(b)$ has size $C$. Choose a label $j$ for which no $x\in B$ has $T_x=\{j\}$, possible since $|B|=5$. Every $x\in B$ seeing $j$ also sees a label adjacent to $j$. In fact $x$ belongs to a full $Q_i$, so if $i\ne j$ use $i$, and if $i=j$ use any other member of $T_x$. Thus each $jx$ is marked. The only other contact of $j$ in $N(b)$ is $s$, also by a marked edge. No two of these contacts are adjacent since the spokes at $b$ to $B$ are bare, and $s$ misses $P$. Hence $N(b)+j$ is safe, a contradiction proving (16).

**Conclusion.** Combine (13) and (15), with $n=8+|U|+C-6-v$, to obtain
$$
          2n\le14C-49-2I-(\ell+a+2v)\le14C-51-2I.
$$
The left side is even. This gives (12), and in particular a putative first failure would have $M(C)\le7C-27-I$.

## 3. A uniform triangle-free lower bound

**Lemma.** For every $q\ge12$,
$$
                              M(q)\ge 7q-26 .                       \tag{17}
$$
Use the ordinary merge of [94, §3][94],
$$
          M(i+j)\ge M(i)+M(j)+i+1
          \quad(1\le i\le j,\ j\ge3).
$$
In particular $i=1$ gives a gain of four using $M(1)=2$. The finite inputs below are triangle-free graphs of order $n$ with no independent $(q+1)$-set. They do not assume any exact Ramsey value.

| $q$ | $n$ | Edges | Construction |
|---:|---:|---:|---|
| 12 | 58 | 348 | Two 29-point layers as in [check.py](check.py) |
| 13 | 66 | 420 | M. Kolodyazhny, [3-14-66-1][k66] |
| 14 | 73 | 486 | M. Kolodyazhny, [3-15-73-1][k73] |
| 15 | 81 | 567 | G. Exoo, [3-16-81-1][e81] |
| 16 | 91 | 728 | 1, 4, 10, 15, 23, 28, 37, 42 |
| 17 | 97 | 776 | 1, 5, 13, 22, 29, 33, 41, 47 |
| 18 | 105 | 945 | 1, 4, 6, 21, 23, 38, 40, 49, 51 |
| 20 | 121 | 1,210 | 1, 3, 9, 17, 25, 27, 32, 40, 46, 51 |
| 23 | 142 | 1,633 | 1, 3, 5, 7, 15, 28, 34, 36, 45, 47, 58, 71 |
| 26 | 171 | 2,223 | 1, 3, 8, 18, 30, 42, 49, 56, 58, 65, 69, 75, 81 |

The numerical lists are steps on $\mathbb Z/n\mathbb Z$, used with both signs. The 29-point layers have steps $4,6,7,9$ and $4,6,13,14$ respectively, with cross offsets $0,2,3,5$ from the first layer to the second. [Small.graph6.txt](Small.graph6.txt) contains the three individual graph6 fields in order from the Ramsey Graph Repository records [66][raw66], [73][raw73] and [81][raw81]. We use the graphs themselves. Neither the status nor an independence number supplied by the repository is an input to the verification.

For missing ranks through 31 take four-point steps starting from the most recent displayed rank. In order from 12 to 31 the resulting lower bounds are
$$
 \begin{array}{rrrrrrrrrr}
 58&66&73&81&91&97&105&109&121&125\\
 129&142&146&150&171&175&179&183&187&191 .
 \end{array}
$$
For the rest of the starting interval use these merges.

| Rank | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Smaller summand | 16 | 16 | 17 | 17 | 18 | 17 | 18 | 19 |
| Lower bound | 199 | 205 | 212 | 220 | 229 | 236 | 245 | 250 |

Each entry reaches $7q-26$. For $q\ge40$, merge 20 with $q-20$, gaining at least $121+21=142\ge7\cdot20$. This proves (17) by induction. In particular $M(20)\ge121$ independently excludes the proposed numerical equality at 115.

### Verification of the finite inputs

[Seeds.cpp](Seeds.cpp) constructs each graph in two ways, compares the rows and checks looplessness, symmetry and absence of a common neighbour across every edge. The graph6 decoder reads the upper triangle in increasing order of the larger endpoint. The other decoder addresses each bit directly. For the step graphs one construction inserts undirected steps and the other compares pairwise circular distances. The checker verifies translation invariance before either symmetry reduction.

The two independent-set decisions are exhaustive.

* **Minimum degree.** On a nonempty candidate domain let $v$ have minimum degree $d$. Any nonempty independent selection omits at least $d$ points, by considering the neighbours of one chosen point. A solution using at most one neighbour of $v$ can include $v$ by insertion or exchange. Otherwise branch on its first selected neighbour and a later one. Remove earlier neighbours and the two selected closed neighbourhoods. This covers all solutions. Only in the six circulants do we anchor the initial selection at zero by translation.
* **Clique cover.** Greedily partition the candidates into cliques. A selection requiring $k$ points has a last point in block $k$ or later, in the order the blocks are built. Branch backwards over those possible last points and remove later points and the chosen point's neighbours. For the six circulants, independently rotate a shortest cyclic gap $d$ to start at zero. Test every allowed $d\le\lfloor n/(q+1)\rfloor$ with $0,d$ chosen and all shorter circular distances forbidden. This preserves a putative selection having that shortest gap. The other four graphs use the full vertex set in both procedures.

Both procedures rejected every proposed independent $(q+1)$-set. The exact recursion call counts for the two checks are below.

| $q$ | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|
| Vertex | 13,771 | 37,133 | 92,072 | 354,164 | 57,238 |
| Cliques | 41,788 | 63,465 | 173,992 | 2,093,447 | 52,694 |

| $q$ | 17 | 18 | 20 | 23 | 26 |
|---|---:|---:|---:|---:|---:|
| Vertex | 180,158 | 158,622 | 1,234,457 | 2,181,344 | 35,802,344 |
| Cliques | 50,801 | 143,468 | 266,556 | 2,850,767 | 3,850,812 |

The six step sets were obtained in temporary searches over symmetric connection sets. Some discovery runs reached time limits. The proof uses only these displayed examples and the completed decisions on them. It does not require a classification of step sets or any bounded edit-cost or order-specific price search.

## 4. Scope, checks and hand-off

Together (12) and (17) prove (10), contradicting $n=M(C)+1$. The first-failure result uses the link from [53][53] and the maximum-bare choice. More generally the comparison holds whenever the hypotheses of the order lemma in §2 hold at $C\ge12$. The bound in §2 is independent of the numerical witnesses. The direct equality argument in §1 is independent of both §§2–3.

**For study 111.** Remove this entire six-marked, one-bare weak-triangle case in the maximum-bare minimizer. No further crossing matching analysis is required for it. The next missing step for a general weak-edge exclusion is a reduction to these local hypotheses or a separate treatment of the other links. The result does not transfer the diameter assumption to a minimum-bare choice or resolve the unrestricted comparison.

**Lean.** [Equality102.lean](Equality102.lean) imports only [Weak102.lean](Weak102.lean) directly. In `Erdos151.Weak102.Equality`, `return_label` and `row` prove the safety rules used above. `local_count` proves (14) on every six-bit mask by kernel reduction, with zero contribution for the empty mask. `sum_count` adds it on arbitrary lists with repetitions. `bare_row` proves the numerical part of (16) given the tight-case contradiction. `tight_return` proves the final graph contradiction from the full-row assignments, bare spokes, missing singleton and maximal neighbourhood. `ceiling` proves (12) from the row data. `floor` proves (17) from the ten graph bounds, rank one and the ordinary merge. `comparison` combines the conclusions. Extraction of these data, the incidence and pigeonhole steps in the tight case, the order test and the matching argument are on paper. The graph computations are separate finite checks and are not imported into Lean.

**Reproduction.** The preceding head was `abe4596d7f5f9a392a230ee00bcd2895c3783506`. The refreshed source remained `87c8681278f2e15bf684953322c1deff75651eba`. No other Round 8 branch supplied any input. Run from the branch root with a C++20 compiler and Lean 4.33.1.

~~~bash
set -eu
base=87c8681278f2e15bf684953322c1deff75651eba
git rev-list --parents "$base..HEAD"
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git diff "$base" HEAD
cd RamseyRelative/Parallel/102-pentagon
out=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic Seeds.cpp -o "$out/seeds"
"$out/seeds"
lean -DwarningAsError=true -o "$out/Weak102.olean" Weak102.lean
LEAN_PATH="$out" lean -DwarningAsError=true -o "$out/Equality102.olean" Equality102.lean
(cd "$out" && export LEAN_PATH="$out" && leanchecker -v Weak102 && leanchecker -v Equality102)
~~~

Both compilations and individual kernel replays passed. The nine new axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. A separate build with `-O2 -fsanitize=undefined -fno-sanitize-recover` also completed with identical counts.

[53]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[94]: https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md
[k66]: https://www.ramseygraphs.org/graph/3-14-66-1
[k73]: https://www.ramseygraphs.org/graph/3-15-73-1
[e81]: https://www.ramseygraphs.org/graph/3-16-81-1
[raw66]: https://www.ramseygraphs.org/api/graph/3-14-66-1.json
[raw73]: https://www.ramseygraphs.org/api/graph/3-15-73-1.json
[raw81]: https://www.ramseygraphs.org/api/graph/3-16-81-1.json
