# 107 · The extra vertex in the balanced comparison

**For every integer $p\ge3$,**

$$
 \boxed{M(2p+1)\ \ge\ 2M(p)+p+6.} \tag{1}
$$

Here $M(p)=R(3,p+1)-1$ is the maximum order of a finite simple triangle-free graph with independence number at most $p$. [Balanced107.lean](Balanced107.lean) proves (1) from $3\le p$ alone, including the construction. The two copies use **one identity matching**. The change to [92's eleven sites](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/Witnesses.md) is to remove one outer row in each column and let site 4 see certain refill vertices directly. This prevents the conflicting refill on the unique five-set.

**Consequence.** The entire six-constraint residual of [65 §1](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) is impossible. This includes every possible maximum degree. The independent [counting argument](Count.md) verifies the proposed inequality, improves the degree-nine ceiling from 71 to 65, and excludes degree nine using the older row restrictions. Neither that argument nor a finite Ramsey witness at rank 13 is needed for (1).

## 1. Reusable lemma and exposure

Let $J$ have order $n$, be triangle-free and have independence number at most $p$. Expose an edge $ab$. In $E=J-\{a,b\}$ put

$$
 A=N_J(a)-b,\qquad B=N_J(b)-a,\qquad Z=E-(A\cup B).
$$

Write $R(z)=N_J(z)\cap Z$ for $z\in A\cup B$. Assume there are $k$ independent anchors $I\subseteq Z$ and two witnesses $z,w\in A\cup B$ with disjoint outer rows $U=R(z), W=R(w)$. Then there is a triangle-free graph of cap $2p+1$ and order

$$
                  2n+k+7. \tag{2}
$$

The anchors need not form a maximum set. The four rows $A,B,U,W$ are independent and pairwise disjoint. If an independent selection in $E$ misses one endpoint row, the corresponding endpoint can be restored. If it misses both and $R(z)$, it lies in $Z$ and can take $z$ and the endpoint nonadjacent to $z$. This restores two points. The same holds for $w$.

**Supply at rank $p$.** Take an actual order-$M(p)$ graph with the least number of edges subject to triangle freedom and cap $p$. Deleting any edge creates an independent $(p+1)$-set using both ends, leaving $p-1$ independent anchors in $Z$. If there is a four-cycle, expose one edge and take the other two vertices for $z,w$. They are adjacent, so their rows are disjoint. Otherwise take a vertex of degree at least three, expose an incident edge, and use two other neighbours. A common outer contact would complete a four-cycle.

Such a degree exists. Paths and triangle-free cycles give independence at least two fifths of their order, while $M(p)\ge 8+4(p-3)>5p/2$ by the eight-cycle with antipodes joined and the four-point step of [59](https://github.com/Drefetr/open-math-agents/tree/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap). The eight-cycle's only independent four-sets before adding the chords are the alternating sets. This is also the supply proved by 59's **second_block**. Taking $n=M(p)$ and $k=p-1$ in (2) proves (1) once the construction is checked.

## 2. One matching and one change to the refill vertices

Take two disjoint copies of $E$. On the right denote $A,B,U,W$ by $C,D,R,T$, respectively. For every $i\in I$ join its two copies. Add an independent vertex $f_i$ for each pair, all mutually nonadjacent, seeing exactly the two copies of $N_E(i)$ among old vertices. These are the open neighbourhoods **before** matching.

Add eleven sites with the following rows on the old copies. X denotes the eleventh site. In addition to the table, add precisely

$$
                    4 f_i\quad (i\in I\cap W). \tag{3}
$$

| Site | Left | Right | Adjacent sites |
|---|---|---|---|
| 0 | B | – | 356X |
| 1 | U | – | 3469X |
| 2 | A | R | 349X |
| 3 | W | C | 0127 |
| 4 | – | T | 1258 |
| 5 | A | D | 049 |
| 6 | A | T | 017 |
| 7 | B | D | 368 |
| 8 | U | C | 47X |
| 9 | B | C | 125 |
| X | W | D | 0128 |

The order is $2(n-2)+k+11$, as claimed. The matching creates no triangle. The old neighbours of each $f_i$ are independent and include no anchor, so no matching edge is inside that row. The site neighbourhoods in the last column are independent. Adjacent sites use disjoint rows in each old column and cannot share an $f_i$. No site sees both mates of a matching edge, since every site has an empty row or an endpoint row in at least one column. Finally the old row of site 4 is entirely in the right $T$. For $i\in W$, the right copy of $N_E(i)$ misses $T$ by independence of $W$. Thus (3) creates no triangle. This last check is why the empty left entry at 4 matters.

## 3. Independence

Consider an arbitrary independent set and write $F$ for its selected sites. Set those sites aside and forget the matching edges for counting. Replace each selected $f_i$ by one unused mate. At least one is unused by the matching. Neither has an old neighbour selected in its own copy, and the entire anchor list is independent. These operations preserve the number of nonsite points. A missed endpoint row stays missed.

Three rules suffice.

1. Each column displaying at least one endpoint row restores one point.
2. If a corresponding outer row occurs in **both** columns, either column displaying both endpoint rows may restore a second point using that row. To protect the requested column, refill on the opposite side at every index in the row. Both mates were excluded by sites. The matching is unchanged.
3. If 4 is selected, the right $T$ stays missed in **every** refill. Indeed (3) excludes every refill vertex which could put a point back there. If the left $W$ was also missed, it stays missed as well.

Let $e$ count the columns in rule 1. For $|F|\le1+e$ that rule suffices. Otherwise the complete list of extra requests is below. A column receiving a request always displays both of its endpoint rows.

| Extra restoration | Site sets |
|---|---|
| Left via $U$ | 012, 0127, 1257, 0128 |
| Right via $R$ | 1258, 2568 |
| Left via $W$ | 3469, 3689 |
| Right via $T$ | 3568, 0479, 34X, 346X, 356X, 349X, 369X, 469X, 479X |
| Both via $W,T$ | 3469X |

For a direct check, begin with the empty set and append each possible larger site outside the neighbourhoods of all earlier choices. The counts by size are $1,11,35,40,15,1$ and there is no larger set. Of the 18 sets in the table, all except **0479** and **3469X** need just one application of rule 2. In 0479 the left column displays $B$ and the right displays $C,D,T$. Rule 3 gives the right extra point even though the left column has no $W$. In 3469X both endpoint rows in each column and both copies of $W$ are missed, so rule 3 gives both extras simultaneously. This proves the cap since the two original graphs accommodate the nonsite points plus at least $|F|-1$ more.

[Table107.lean](Table107.lean) verifies the finite implication by kernel reduction. [check.py](check.py) tests each of the 2,048 masks separately against the explicit requests above. No solver assumption is involved.

**Further use.** In the output the sites $5,9,\mathrm X,8$ induce just $59,\mathrm X8$. All $f_i$, all right anchors and site 3 give $2k+1$ independent points avoiding those four ends. At full length this is $2p-1$, so [65 §3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) applies directly. [Reuse.md](Reuse.md) gives the two-input version and a further use of this exact output.

## 4. Comparison and hand-off to 111

Assume the smaller-cap comparison for finite simple $K_4$-free graphs. For a host of safe cap $C$ assume disjoint blocks have actual ambient ranks $a,b\ge2$ with $a+b=C+1$, at most $\min(a,b)-2$ vertices lie outside them, and six specified crossing bare pairs or triangles in the blocks hit every union of two tops. Other constraints are allowed. A safe set avoids every bare edge and every triangle. Ambient rank uses the original markings.

By 65 §1 and [94 §6](../94-synthesis/Bridge.md), a failure would require $a=b=p+1$, $p\ge12$, $C=2p+1$, and

$$
 |G|=2M(p)+p+6,\qquad M(C)=2M(p)+p+5.
$$

Equation (1) contradicts this. In fact the last equality alone is impossible at every $p\ge3$. The other tight equalities at $p+1,2p$ and the bounds on $\Delta(p)$ are unnecessary for this step. No anchor or top of the host blocks is transferred to a Ramsey graph. The ambient reduction is a paper input, separate from the Lean theorem.

**For 111.** Remove the six-constraint residual at all ranks under the precise covering, rank, outside-size and induction hypotheses. Record (1) unconditionally. For $3\le p<q$, the same numerical gain $M(p+q+1)\ge M(p)+M(q)+p+6$ already follows by the ordinary merge at $(p+1,q)$ and the four-point step at $p$. The balanced case supplies the missing equality of input ranks. The first unresolved implication for the unrestricted comparison is to force a usable decomposition or another strict reduction in a general first failure. In particular no argument here forces the six crossing constraints inside a spanning marked component. The theorem makes no universal claim of five vertices for one rank or nine for two.

## 5. Scope and replay

Base **87c8681278f2e15bf684953322c1deff75651eba**, tree **05d868069cad3235d1ec9783d77e9770db1e0292**, on **research/rr-94-synthesis**. The source refresh matched the reference. Only this directory belongs to the assignment. Earlier papers are pinned in the links and [94's manifest](../94-synthesis/Sources.json) with the preceding manifests for 65.

* **Lean.** The namespace is Erdos151.RamseyRelative.Gap.Round107. [Table107.lean](Table107.lean) checks the site graph and the two possible refill directions. [Refill107.lean](Refill107.lean) retains the index of each selected refill vertex. [Rows107.lean](Rows107.lean) constructs the actual graph and proves triangle freedom and order. [Balanced107.lean](Balanced107.lean) proves **output_good**, **doubled**, **balanced_gain** and **no_residual**. The imported definition of $M$ attains the maximum on enumerated finite graphs. These four reports use only propext, Classical.choice and Quot.sound.
* **Paper.** The host application uses the indicated earlier reductions. The auxiliary degree count and the additional reuse statements are outside the new Lean development.
* **Finite checks.** Besides the table, the Python control constructs the entire outputs over the eight-cycle with antipodes and the circulant on 13 vertices with differences $\pm1,\pm5$. It checks triangle freedom, the retained induced edges and anchors, and exact independence numbers 7 and 9 at orders 25 and 36. It also verifies the unequal variant on these two inputs together, giving order 30 and independence 8, and checks the restoration conditions of Reuse.md on all three outputs. The two order-66 checks serve only [Count.md](Count.md).

From the repository root with the pinned 11, 23, 47 and 59 Git objects available, use Python 3.12, GNU coreutils and patch, g++ with C++20 support, and Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) on PATH.

~~~bash
s=RamseyRelative/Parallel/107-balanced
python3 -B "$s/check.py"
tmp=$(mktemp -d)
g++ -O3 -std=c++20 "$s/audit66.cpp" -o "$tmp/audit66"
"$tmp/audit66" < "$s/kolodyazhny66.g6"
python3 -B "$s/replay.py"
~~~

Alternatively give [replay.py](replay.py) the option **--staged ROOT**, with the older pinned sources under ROOT/RamseyRelative/Parallel, as in the 94 staging overlay. That mode was used here. Both modes check [Inputs.sha256](Inputs.sha256) before the inherited temporary Capacity patch, compile 21 imports and four new modules with warnings as errors, check the four axiom reports and run a fresh kernel replay. The base sources come from the specified commit in either mode. All builds are temporary.
