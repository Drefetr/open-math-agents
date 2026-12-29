# A rank-thirteen merge and finite bounds for a sixteen-cut

Write $M(r)=R(3,r+1)-1$. In the least-failing-cap setting of [94 §2](https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md), suppose a host of order $M(C)+1$ has two anticomplete unsignable shores separated by sixteen vertices. The smaller-rank-thirteen possibility is now confined to the following ranges. They are **necessary conditions**.

| $m=M(13)$ | Other shore rank $b$ |
|---:|---:|
| 67 | impossible |
| 68 | 19–25 |
| 69 | 19–124 |
| 70 | 19–1821 |
| 71 | 19–12843 |

Indeed [104 §7](https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/Thirteen.md) and [106 §5](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/Sixteen.md) give $67\le m\le71$, $b\ge19$, $C=b+13$ and
$$
                 M(b+13)=M(b)+m+14.                         \tag{1}
$$
For $b=16,17,18$ the required values of $m$ are at least $76,75,73$ respectively, explaining the lower endpoint 19. The rank-twelve alternative is excluded by 106. Here we bound the partner in (1) using a new right input for the overlapping-row construction. No transfer of the actual host adjacencies to a Ramsey extremizer is needed.

## 1. A fixed graph on the right

An $(h,k)$ exposure induces $h$ disjoint edges and $k$ isolates with no other edges. The new order test for $1\le h\le7$ is
$$
 \boxed{\ \alpha(A)\le b,\quad A\text{ triangle-free with an }(h,13-h)
 \text{ exposure}\quad\Longrightarrow\quad
 M(b+13)\ge |A|+79+h.\ }                                    \tag{2}
$$
In particular the width seven gain is 86. For $h=m-64$, applying (2) to any rank-$b$ extremizer contradicts (1) by one vertex.

Use [Kolodyazhny's graph on 66 points](https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/kolodyazhny66.g6), numbered from zero in graph6 order. It has independence thirteen. The following right data use the notation and orientation of [106 §2](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/README.md). The anchors are $2,10,13,15,25,59$.

| $i$ | $u_i,v_i$ | $R_i$ | $S_i$ |
|---:|---|---|---|
| 0 | 3,12 | 13,41 | 15,64 |
| 1 | 16,27 | 15,25 | 10 |
| 2 | 34,40 | 25 | 2 |
| 3 | 53,60 | 10 | 25 |
| 4 | 43,46 | 10 | 2 |
| 5 | 18,49 | 10 | 2 |
| 6 | 50,58 | 5,8,10 | 2,24 |

For a shorter list keep the first $h$ entries. For each discarded pair add its $u$ to the anchors and to every retained $S_i$, and its $v$ to every retained $R_i$. The following is a finite verification rule for every length. Remove all $2h$ ends to obtain $E$, write $L_i,D_i$ for the two endpoint neighbourhoods there, and put $W_{i0}=R_i,W_{i1}=S_i$. Check the exposure, independence and disjointness of the two extra rows on each line, and their avoidance of $L_i\cup D_i$. For $W_{i0}$ offer $u_j$ when $j>i$ and $v_j$ when $j<i$. For $W_{i1}$ reverse the offers. Each extra row misses the neighbours of every unoffered end on a different line. In the union of the offers with
$$
                     E\setminus(L_i\cup D_i\cup W_{it})
$$
there is no independent twelve-set. These are all 56 ordered tests over the seven lengths. [width.py](width.py) checks each directly by branching on the largest selected label. It also verifies triangle freedom and the absence of an independent fourteen-set. The exposure gives the matching lower bound thirteen.

Thus the six-site copies of 106 §2 apply with $A$ on the left. In particular a shared anchor in several extra rows works with the same left-first refill. The output has cap $b+13$ and order $|A|+66+2h+13-h$, proving (2). The left needs only $13-h$ anchors. No preparation at the output cap is asserted here.

## 2. Finding the exposure

Here is a linear sufficient test for the five useful widths. The order threshold in each row is strict. The auxiliary columns are used below.

| $h$ | $k=13-h$ | Minimum $b$ | Sufficient $n=|A|$ | $r$ | $c$ | $s_0$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 40 | $n>6b$ | | | |
| 4 | 9 | 32 | $n>7b$ | $27/5$ | $8/5$ | $4/5$ |
| 5 | 8 | 29 | $n>17b/2$ | $7$ | $3/2$ | $3/4$ |
| 6 | 7 | 24 | $n>10b$ | $17/2$ | $7/5$ | $3/4$ |
| 7 | 6 | 24 | $n>34b/3$ | $10$ | $4/3$ | $2/3$ |

We generalise the matching counts in [106 §4](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/README.md). Set $p=h-1$ and suppose there is no $(h,k)$ exposure. The following inequalities apply whenever $n>(2p-1)b-(p-1)^2$. Greedily take an edge and discard the union of its two endpoint neighbourhoods including the ends. After $i$ choices the remaining graph has cap $b-i$, by appending one point per chosen edge. Each step therefore costs at most $2(b-i)$. After $p-1$ steps more than $b-p+1$ vertices remain, so a $p$-edge induced matching exists.

Choose such a matching maximising the order $f$ of the set $F$ missing all the ends. Put $s=\alpha(A[F])$, $D=n-f$. Then $s\le b-p$ and $D\le2pb-p(p-1)$. The graph on $F$ contains no $(1,k)$ exposure. Fix a maximum independent $L$ of $F$. Each point of $F-L$ hits at least $s-k+1$ members of $L$ since one contact plus $k$ untouched points is forbidden. Counting into $L$ costs at most $s^2$. At $s\ge2k-1$ the supports intersect pairwise, so $F-L$ is independent. Hence
$$
 f\le U_k(s)=
 \begin{cases}
  M_s^+ & s\le k+1,\\
  s+\lfloor s^2/(s-k+1)\rfloor & k+2\le s\le2k-2,\\
  2s & s\ge2k-1 ,
 \end{cases}
$$
where $M_s^+$ are the [108 ceilings](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/Endpoints.md) $0,2,5,8,13,18,23,29,36,43,51,59$. Below the last range the five bounds on $f$ in table order are $60,51,43,36,30$. At width three this already gives $n\le4b-2+\max(60,2b-4)$, proving the first row.

**Private rows.** The $2p$ open neighbourhoods of the ends cover $D$ points. A point belongs to a private row if covered exactly once. The total size of those rows is at least $P=2D-2pb$. Each is independent and has size at most $b-p+1$, since it can take one end of each other pair. Choose the pair of largest combined private size and denote its two private rows by $X,Y$ of sizes $x\ge y$. Thus $p(x+y)\ge P$.

There are at most $x(b-y)$ edges from $X$ to the outside of $X\cup Y\cup F$. Indeed in this induced graph the degree sum on every edge is at least $x+y$. Otherwise exchanging the chosen pair for that edge increases $f$, since every vertex here misses the other pairs. The original end defining $X$ lies in $Y$ and has degree exactly $x$ here, giving degree at least $y$ at each point of $X$.

For $d\ge0$ count exterior points with more than $d$ contacts in $X$. Each of the next two lines is a lower bound when its condition holds.
$$
\begin{array}{ll}
 G_d=D-x-y+2(p-1)(x-b-pd) & ((p+1)d\le x-k),\\
 H_d=P-x-y+2(p-1)(x-b+p-2-2d) & (3d\le x-k).
\end{array}
$$
For the first line partition the exterior among the $2(p-1)$ neighbourhoods of the other ends. A point meeting just the chosen pair would be private, since a triangle forbids meeting both ends. In each resulting class the points with at most $d$ contacts cover at most $pd$ positions of $X$. Otherwise an inclusion-minimal family covering their union contains $p+1$ members with private representatives. These induce $h$ edges and leave $k$ untouched anchors. So the low group with at least $x-pd$ untouched positions is independent.

For the second line use only the other $2(p-1)$ **private** rows. In each, coverage exceeding $2d$ by the low group would give three edges with private representatives. The $p-2$ unused pairs complete the matching and miss all six ends and the anchors. Also the low group and its untouched positions can take one endpoint from each unused pair. This proves the second line. Summing the stronger available count at each threshold gives
$$
    \sum_{d\ge0}\max(0,G_d,H_d)\le x(b-y),                  \tag{3}
$$
omitting inapplicable terms. The same inequality holds on interchanging $x,y$.

**Contacts with $L$.** In any private row the supports on $L$ of points with at most $d$ contacts are nested if $2d\le s-k$. Incomparable supports would supply two exclusive representatives and $k$ untouched anchors, and the other $p-1$ pairs give the remaining edges. Thus the union has size at most $d$. All the low group can take the untouched part of $L$ and one endpoint of each other pair. Counting contacts into $L$ gives
$$
 \sum_{2d\le s-k,\ d\ge0}\max(0,P+2p(s-b+p-1-d))\le bs.    \tag{4}
$$

## 3. Closing the linear tests

For the last four rows first suppose $D\ge rb$. Thus $P\ge(2r-2p)b$ and $x+y\ge cb$, where $c=2r/p-2$. Sum just $H_d$ in (3). There are $t\ge(x-k+1)/3$ terms and $t-1\le(x-k)/3$. In the difference between this sum and $x(b-y)$ the coefficient of $y$ is $x-t\ge0$, so substitute $y=cb-x$ and $P=(2r-2p)b$. Bound the average summand below using the upper bound on $t-1$, then its positive lower bound times $(x-k+1)/3$ gives the following lower bounds on nine times the difference.

| $h$ | Lower bound |
|---:|---|
| 4 | $x(3b-x-16)+96b/5-384$ |
| 5 | $3(x^2+21b/2-196)$ |
| 6 | $x(7x-18b/5+32)+216b/5-768$ |
| 7 | $x(11x-7b+80)+50b-900$ |

Each is positive for $cb/2\le x\le b$ at the stated budgets. This contradicts (3).

If $D<rb$, then $f>2s_0 b$ by the order threshold. This exceeds the small residual bound in each case, so $s>s_0 b$. Substitute $P\ge2n-4s-2pb$ in (4). The number of terms is at least $(s-k+1)/2$, and twice the average threshold $d$ is at most $(s-k)/2$. Ignoring truncation at zero, the average summand is therefore strictly greater than the corresponding entry below.
$$
 \begin{array}{c|cccc}
 h&4&5&6&7\\ \hline
 &2b+s/2+51/2 & b+2s+40 & 7s/2+115/2 & 5s-4b/3+78
 \end{array}
$$
These bounds exceed or equal $2b+37,2b+40,2b+57,2b+78$ respectively. Multiplying by $(s-k+1)/2$ exceeds $bs$ in every case by $s>s_0 b$ and the minimum budgets. This contradicts (4), finishing the exposure proof.

## 4. Reproducible integer ranges

Use the positive orders in [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md), [104](https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/README.md), [106](https://github.com/Drefetr/open-math-agents/blob/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal/Verification.md) and [108](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/Endpoints.md). Let $T(b)$ be a lower bound on $M(b)$, $W(b)$ a prepared lower bound as in [110](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md). At rank three use $T(3)=8$. From four take the maximum for $W(b)$ of
$$
 T(b-1)+4,\quad T(i)+T(b-i)+i+1,\quad W(i)+W(b-i)+i+2,
$$
using $3\le i\le b/2$ in the second term, $4\le i\le b/2$ in the third. For speed the control takes only a subset of these splits. Take $T(b)$ to be the larger of $W(b)$ and any available positive seed. In particular no unprepared seed is directly used as a prepared child.

| Width | Unconditional linear test from $B$ | With (1) from | Additional ranks tested with (3)–(4) |
|---:|---:|---:|---:|
| 3 | 40 | 40 | 19–39 |
| 4 | 46 | 33 | 26–32 |
| 5 | 235 | 201 | 125–200 |
| 6 | 1855 | 1822 | |
| 7 | 13002 | 12844 | |

For the unconditional column check the linear test on $B\le b<2B$. Every larger rank follows by splitting off $B$ and using the ordinary merge on actual extremizers. Below $B$ at equality (1), use $n_0=\max(T(b),T(b+13)-78-h)$, since $m=64+h$. In the last column greediness is checked at $n_0$. For each $s$ substitute $D=n_0-U_k(s)$, discarding $D>2pb-p(p-1)$ or a violation of (4). The smallest remaining $D$ weakens (3) for all possibilities. Check both directions over every $1\le y\le x\le b-p+1$ with $p(x+y)\ge2D-2pb$. None survives. These are paper arguments with exact finite checks. There is no new Lean claim.

Run `python3 -B width.py` from this directory with the staged streams alongside it, or pass the staged `RamseyRelative/Parallel` directory as the single argument. The only file read by the control is the 66-point graph. The positive seeds and prior order ceilings have their own checks in the cited streams.
