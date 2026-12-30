# The 5,4,4 window after the small trace tests

**Partial result.** Every repeated four-element trace forces an additional common neighbour of the repeated pair, four distinct exterior witnesses and exchanges on actual maximum independent sets. There is an exact obstruction for an entire family of nine-point replacements, expressed as a transversal problem on the overlaps of two rows. It does not settle the window.

Use [125](https://github.com/Drefetr/open-math-agents/tree/1fa5475c4851b7c477fbe5bb1d705007c79c9f21/RamseyRelative/Parallel/125-gains) and [128](Bridge.md). Let $M(r)=R(3,r+1)-1$, $m=M(q)$, $q\ge13$ and
$$
 M(q-1)=m-5,\qquad M(q+1)=m+4,\qquad M(q+2)=m+8.
$$
Work throughout on one arbitrary triangle-free $J$ of order $m$ with $\alpha(J)\le q$. A top is an independent $q$-set. An anchor for an edge is an independent $(q-1)$-set missing both closed neighbourhoods. The constructions only use the cap. The obstruction uses failure of nine. In particular the new local conditions do not consume the preceding five. Section 7 records the separate order test.

## 1. A repeated trace

Take distinct $1,2$ outside $N[3]$ with
$$
 N(1)\cap N(3)=N(2)\cap N(3)=S,\qquad |S|\ge3.
$$
The digits are independent since 1 and 2 share a neighbour. Write
$$
 D=N(1)\cap N(2),\quad X=D\setminus S,\quad F=J-(D\cup\{1,2,3\}),\quad R_i=N(i)\cap F .
$$
Thus $D$ is independent and is exactly the set seeing two or more digits. For $E\subseteq F$ write $P(E)=D\setminus N(E)$, where $N(E)$ is the union of open neighbourhoods. If $E$ plus some subset of $D$ is a top, that subset must equal $P(E)$ by maximality.

**Theorem A.** For every ordered choice of distinct $a,u,v\in S$ there is an independent $E\subseteq F$ such that
$$
\begin{aligned}
&E\cap(R_2\cup R_3)=\varnothing,\qquad
\varnothing\ne E\cap R_v\subseteq R_a,\\
&P=P(E)\subseteq D-\{a,u,v\},\qquad P\cap S\ne\varnothing,\qquad
|P|\ge2,\qquad |E|+|P|=q. \tag{A}
\end{aligned}
$$
The same statement holds exchanging 1 and 2. The top need not be the same.

Consequently repetitions of size three are excluded again. When $X$ is empty, even size four is excluded. At size four write $S=\{a,u,v,w\}$. Then $P=\{w\}\cup Y$ for a **nonempty** $Y\subseteq X$. The same $E$ gives the two tops
$$
 E\cup Y\cup\{w\},\qquad E\cup Y\cup\{3\}.
$$
Indeed $Y$ misses 3. Thus $E\cup Y$ is an anchor for $3w$ with a prescribed exterior trace. If $|Y|=1$, $E\cup\{2,3\}$ is a third top and $E$ must see 1 since otherwise all three digits could be added. In particular this holds whenever $|X|=1$.

**Four distinct exterior witnesses.** For every pair $a,v$ in the four-set and each $w$ outside that pair in the four-set, a point $t\in F$ sees $a,v$, misses $w$, and misses some point of $X$. Take $t$ from $E\cap R_v$ in (A). There are twelve such pair-and-omission requests. A point seeing $j$ of the four can serve at most $\binom j2(4-j)$ requests, at most three. At least four distinct points are needed. At equality their traces are the four three-subsets. Indeed each must serve three requests and all four omissions must occur. For every pair $a,v$ its codegree is at least four, counting the three digits and one witness. If it is exactly four, the unique exterior witness misses both other elements of $S$.

## 2. Construction and proof of A

Take the 15 sites 0 through E of table 123 of 125 §2, with its F site removed. Hexadecimal site names refer to new vertices. The rows are

~~~text
site  0 1 2 3 4 5 6 7 8 9 A B C D E
row   1 1 1 2 2 2 3 3 a a a U u V v
~~~

A digit or lowercase label denotes its full $R$ row. Here $U=R_u-R_a$, $V=R_v-R_a$. The edges are in [trace_window.py](trace_window.py), constant BASE. Keep $F$ induced. For each remaining $d\in D-\{a,u,v\}$ add a separate copy site with old row $R_d$. Join it to sites **0125** for $d\in X$ and **01257** for $d\in S$. No two copy sites are adjacent. This second choice permits extra common neighbours of all three digits. The order gain is $15+|D|-3-(3+|D|)=9$.

The old rows are independent. Digit rows are disjoint from each other since all overlaps were deleted. Rows of adjacent original vertices are disjoint. The only additional base disjointness tests are AB and 9D, paid by subtraction. Both prescribed sets of site neighbours of a copy are independent and use only digits seen by its original. Hence the whole graph is triangle-free.

Let $I$ be the independent base-site mask, $E$ the independent old part and $P$ the originals of the selected copies. Always restore $P$ in $J$. In addition restore the largest compatible independent subset of the digits whose rows were selected and the distinguished points whose full rows were blocked by selected sites. If the resulting extra count is $b$, then $|I|\le2+b$ pays for the whole selection. This test uses no upper bound on copy multiplicities.

The finite check leaves exactly mask **2050** (sites 4,6,D), with a common copy selected, possibly also copies in $X$. Its size is three. Excess forces $|E|+|P|=q$, so $P=P(E)$ and every omitted member of $D$ sees $E$. The two digit rows allow restoring 2 and 3 instead of the copies, giving $|P|\ge2$. Site D excludes $R_v-R_a$, proving (A). Conversely any (A) selects this mask and the copies of $P$ for size $q+3$. Thus **absence of (A) for any one ordering gives a nine-point replacement**.

## 3. A second top avoiding both repeated digits

**Theorem B.** If $X\ne\varnothing$, for each $a\in S$ there is an independent $E\subseteq F$ with
$$
 E\cap(R_1\cup R_2)=\varnothing,\qquad
 P(E)\subseteq S-\{a\},\qquad |P(E)|\ge2,\qquad |E|+|P(E)|=q. \tag{B}
$$
In particular $E$ hits **every** $R_x$ for $x\in X$. This is a different demand from (A), where at size four some $x$ is necessarily missed.

Choose $u\in S-\{a\}$ and $v\in X$. Use BASE 12 with the same row line. Copy neighbourhoods are now **0245** for remaining $X$ and **04567** for remaining $S$. The same triangle tests apply with the weaker incidence of $v$ to the digits. The only exceptional masks are 000E and 100E with common copies only, at least one. Both block digits 1 and 2. The latter also blocks $R_u$ at site C. Restore the selected copies plus $u$ in the latter case. The mask sizes are three and four respectively, so excess again forces a top, with its entire $D$ part in $S-\{a\}$. The two digits give the lower bound of two. This proves (B).

## 4. An exact test when the first obstruction survives

Fix the ordering in A and put $B_0=(R_a\cap R_v)-R_u$. For **any** $Z\subseteq B_0$ move precisely those old contacts from site 9 to site D. This preserves the only affected non-digit disjointness 9D. The new rows remain subsets of $R_a,R_v$. In particular every old point seeing $u$ and $a$ still occurs at 9.

Make the following two families of subsets of $F$ from the **original** graph.

* Red sets are $E\cap R_v$ from all solutions of (A).
* Blue sets are nonempty $E\cap R_a\subseteq B_0$ from either of the following two tests, with $E\subseteq F$ independent.
  1. $|E|=q-1$ and $E$ avoids $R_1\cup R_u$.
  2. $E$ avoids $R_2\cup R_3\cup R_u$, and there exists nonempty $Y\subseteq X$ with $E\cap N(Y)=\varnothing$ and $|E|+|Y|=q-1$.

**Theorem C.** The shifted output has cap at most $q+2$ **if and only if** $Z$ hits every red set and contains no blue set. Thus a red set disjoint from $B_0$ is already an obstruction to this scheme. Otherwise every inclusion-minimal transversal inside $B_0$ must contain a blue set at a failure. For example, if no red set avoids $B_0$ and there is no blue set, move all of $B_0$. The full test allows a proper subset.

**Proof.** The 2050 excess is precisely an (A) whose $E$ misses $Z$. There are now two more possible masks.

* **1A02** selects 1,9,B,C with no copies. It blocks $R_1,R_u,R_a-Z$. Excess forces $|E|=q-1$ by restoring $u$. If $E$ missed $R_a$ too, restore $a,u$. Thus it gives a blue set of type 1 contained in $Z$. In fact $E$ is an anchor for $1u$.
* **0A88** selects 3,7,9,B with nonempty copies $Y$ in $X$ only. It blocks $R_2,R_3,R_a-Z$ and $R_u-R_a$. Since $Z$ misses $R_u$, it blocks all of $R_u$. Restore $u$ and $Y$. Excess forces $|E|+|Y|=q-1$, and again $E$ must see $a$. This gives a blue set of type 2 contained in $Z$. Here $E\cup Y$ is an anchor for $3u$.

Conversely each contained blue set realizes the stated mask with its defining old set and copies, giving $q+3$. This proves the equivalence. In particular, when $|S|=4$ either some (A) has all of its nonempty $v$ trace seeing both $a,u$, or a blue anchor is forced. In the first case the triple witness misses $w$ and some $x\in X$. In the second case an anchor must exist for **every** minimal choice of contacts hitting the red sets, with its nonempty $a$ trace contained in that choice.

## 5. Beyond repetitions

The unshifted 123 test also works on **any** independent triple with at least three common neighbours. Now delete all contacts seeing at least two digits as $D$. This is independent because any two such contacts share a digit. Choose three common points $a,u,v$. Add copies for the four possible incidence types with the following site neighbours.

| Digits seen | Site neighbours |
|---|---|
|12|0125|
|13|0127|
|23|4567|
|123|01257|

The only surviving possibilities are below. The type column lists exactly the types present among selected copies. A row with alternatives describes different selections.

| Mask | Types present | Restore besides the selected copies |
|---|---|---|
|2050|123 alone or with any subset of 12,13, or exactly 12 and 13|none|
|0470 or 0660|13 only|$a$ or digit 2|
|080E|23 only|digit 1|
|480A|23 only|$v$ or digit 1|

In every row excess forces the restored set to be a top since the mask exceeds the paid size by just one. In the last three rows the digit restoration is legal because every selected copy misses that digit. In the second and fourth rows both alternatives are tops on the same old selection. Thus if any ordering has no such maximum selections the replacement pays nine. This table does not require the repeated-trace hypothesis.

## 6. A genuine obstruction to both shifts in one ordering

Take $b\ge1$, $S=\{a,u,v,w\}$ and $X=\{x\}$. Use all the digit incidences above, with no edges inside the digits or inside $D$. Add the following exterior.

* Two independent $b$-sets $L,R$ joined completely, with $L$ seeing 1 and $R$ seeing 3.
* Two points $i,j$ with edges $ui,ij,jw$.
* A point $p$ seeing $a,v$. In the **single** version add $g,h$ with edges $ag,gh,hv$. In the **double** version instead add a second point $r$ seeing $a,v$.

There are no further edges. The graph is triangle-free. Write $T=\{p\}$ or $\{p,r\}$ respectively, so $B_0=T$. Both versions have exact cap $q=b+5$. With no digits selected, one may use at most $b$ points in the large blocks, one $x$, two on the path $uijw$ and two on the pentagon or square through $a,v$. Taking $D$ and $L$ attains this. With digits present, $S$ is absent, at most three small exterior points are available, and the digits together with $x$ contribute at most two unless all three digits occur. In that case both large blocks are absent and $6\le b+5$.

In the single version take
$$
 E_r=L\cup\{p,i,g\},\qquad E_b=L\cup\{p,j,h\}.
$$
In the double version take $E_r=L\cup T\cup\{i\}$ and $E_b=L\cup T\cup\{j\}$. In both cases $E_r$ gives red set $T$ with $P=\{w,x\}$. The set $E_b$ gives blue type 2 with $Y=\{x\}$ and the same set $T$. Thus no shift works in the single version. In the double version the two contacts have identical neighbourhoods. A red or blue trace containing either must contain both, since its defining top could otherwise be enlarged by the missing twin. Consequently **exactly the two proper nonempty splits work**.

At $b=8$ the two input orders are 29 and 28 and both caps are 13. In the single version both outputs have cap 16. In the double version the four outputs have caps 16,15,15,16 in subset-size order. These are local tests of one ordering, far below Ramsey order. In particular they do not meet the minimum degree bound. Neither proves simultaneous obstruction for every ordering.

[trace_example.py](trace_example.py) constructs the actual graphs and all their shifted outputs, checks triangle freedom and order, and computes independence by branching on inclusion of a vertex. It separately enumerates the old independent selections to test Theorem C. The 16 controls use both versions, $b=1,2,3,8$, and the optional addition of a leaf at $x$ to check the case of empty obstruction families.

## 7. Scope and reproduction

The preceding five gives $|J-N[d]|=M(q-1)-(\deg(d)-4)$. In particular the anchor at $3w$ in §1 is a maximum of the **actual** remainder $J-N[3]$. By 125 its order is at least three short of $M(q-1)$. One cannot identify it with a rank-$(q-1)$ extremizer. The opposite rows in A and B force different selections and give no simultaneous extension of this remainder by the missing vertices.

The first unresolved local case for this repeated-trace argument is four common points with extra pair contacts and the red/blue obstructions for every ordering, together with (B). Their coexistence is unproved. A graph need not have a repeated trace of size at least three in the first place. The broader table in §5 requires a triple with three common neighbours and can itself leave maximum selections. Neither that incidence nor failure of one of the maximum-set tests has been forced on every extremizer. No general nine-point gain is claimed.

Run `python -B trace_window.py` and `python -B trace_example.py` in this directory. The checker exhausts the $2^{15}$ base masks, the support of selected copy types and possible incidences on $a,u,v$, including both placements of an $av$-only contact. It overestimates contacts available to the old selection by allowing every unblocked type at once. Therefore each guaranteed restoration is valid. There are 338 independent masks for 12 and 325 for 123. The output columns are selected types, hexadecimal mask, available distinguished points as bits $1,2,4$ for $a,u,v$, and the extra restoration count. Only the repeated case uses the shifted table. The printed extra shifted cases involving 13 or 23 are outside Theorem C. The general deductions are paper proofs.
