# Excluding internal excess at least 22 with 32 highs

Under the noncolourable assumptions of Order67Lower30, suppose that the original high count is 32. Complete among existing highs and retain those edge labels throughout. Let $A$ be the live support and put $T=|A|$, $J$ the induced marked graph on $A$, $e=2|E(J)|-8T$, $D=\sum_{v\in A}(5-b_v)$. We use $b,h,d=b+h,w=d+b$ and the earlier contact, link and comparison inputs. Every nonempty live restriction has $24\le T\le35$, $e\ge14$ and $2e>T$.

**Claim.** The internal excess is at most 20. The full-excess price vector first proves $\sum_A(h_v-8)<104$. This sum is $e$ plus the number of marked crossings from $A$. Since $e$ is even, it suffices to exclude $22,24,\ldots,102$.

## 1. Improved bound on the loss of excess

Consider any step deleting a live vertex and leaving a nonempty live support. Use the current $A,J$ in this step. Let $C$ be the lost part of $A$, $c=|C|\le11$, and $F=J[C]$ with $m$ edges. A light vertex has degree eight in $J$. Write $r$ for the number of lights in $C$ and $a=c-r$. For a vertex $v$ of $F$ put $d_v=\deg_F(v)$ just in this section.

At a light vertex a witnessing critical graph uses all eight incident edges of $J$. Its link has the minimum-degree and bipartition properties of the prior seven eight-links. They persist on adding the other edges among these neighbours, so the seven-link list applies to the induced link as well. The finite check in Upper32.py gives the following maximum numbers of edges on $d$ positions.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t(d)$ | 0 | 0 | 1 | 2 | 4 | 6 | 8 | 10 | 12 |

For a light $v$ with degree $d$ in $F$, count its neighbours’ degrees by incidences to $v$, inside the neighbourhood and to the other $c-d-1$ vertices. This gives
$$
\sum_{z\in N_F(v)}d_z\le B_0(d)=d+2t(d)+d(c-d-1).
$$
For any other vertex the triangle-free link gives $B_1(d)=d+2\lfloor d^2/4\rfloor+d(c-d-1)$. Summing the left sides gives $\sum d_v^2$. Thus every positive integer $u$ gives
$$
2um\le r\max_{0\le d\le\min(c-1,8)}(ud-d^2+B_0(d))
       +a\max_{0\le d<c}(ud-d^2+B_1(d)).
$$
UpperFloor.cpp uses $1\le u\le40$ and intersects these caps with the old edge caps.

We also use
$$
m\le 4c+a-z_c,\quad (z_7,z_9,z_{10},z_{11})=(14,13,12,11)
$$
at those four values of $c$. Here is a finite proof. Split $C$ into the $r$ lights and the $a$ others. Let $k$ count edges among the others. At each light $v$, let $l,b$ count its neighbours in the two groups within $C$. Among these $l+b$ neighbours write $t,g,f$ for the edge counts within the lights, between groups and within the others, respectively. By Section 2 of Order67StrictCut the $l$ light positions have link degree at most three and induce a matching. Indeed every edge incident to such a position also appears in the same critical witness. We have
$$
k\le f+\binom a2-\binom b2.
$$
The following three expressions each have nonpositive sum over the lights.
$$
Q=t(3l-r-3),\qquad U=l(2b-a)-g,\qquad V=l(2l-r)-2t.
$$

* For $Q$, the three light degrees of any light triangle sum to at most $r+3$ by the light diamond exclusion. Sum over those triangles and multiply by three, using $\sum t$ equal to three times their number.
* For $U$, sum the numbers of neighbours in the other group over the light neighbours of $v$. They contribute at most $g+l(a-b)$, counting first edges towards neighbours of $v$ and then all remaining possibilities. Summing over $v$ gives $\sum lb$ on the left.
* For $V$, sum the light degrees over the light neighbours of $v$. They contribute at most $l+2t+l(r-l-1)$. Summing gives $\sum l^2$ on the left.

The function lost_cap in Upper32.py first uses the ordinary Turán and light edge caps where sufficient. Otherwise, for each $c,a$ and each $0\le k\le\lfloor a^2/3\rfloor$ it enumerates disjoint light and other positions in the seven eight-links with the preceding restrictions. It finds nonnegative integers $A,B,D$ such that every possible record satisfies
$$
r\big[20(l+2b)-AQ-BU-DV\big]<40(4c+a-z_c+1-k).
$$
When there are no records this case is impossible. In the remaining cases $r>0$. Sum and use $2(m-k)=\sum(l+2b)$ to obtain the stated bound by integrality.

If $s$ is the sum of the internal excess degrees of the lost vertices, the excess drop equals $8c+2s-2m$. The previous separate bounds from the crossing cut and lost lights still apply. The resulting checked lower bound on the drop is at least
$$
g(0)=0,\quad g(1)=8,\quad g(2)=14,\quad g(3)=18,\quad g(c)=22\quad(c\ge4).
$$
The value at zero covers deletions of vertices already outside the live support. Since $g$ is nondecreasing and subadditive, any sequence of deletions removing at least $u$ original live vertices and leaving a live support costs at least $g(u)$ excess.

Use the previous weighted recurrence of LiveDeletion and StrongerDeletion, with this additional induced-edge bound, the order range above, and strict $2e>T$. For a candidate of internal degree $8+q$ and retained bare degree $5-y$, use the exact shifted cost
$$
29(16+4y-2q)+14(5-y).
$$
This is the original weighted payment before the optional weakening by $7(y-q)$. UpperFloor.cpp uses the same terminal comparison and the same simultaneous choice tests as Floor.cpp. Write $L$ for the resulting loss. The necessary weighted score is unchanged except for replacing the loss table.

## 2. Summing comparisons at the high roots

Delete the closed neighbourhood of each high $x$ in turn, always starting in the original completed graph. If a live support survives, its excess is at most $E_x=e_{\max}-g(r_x+a_x)$, where $r_x,a_x$ count bare and marked neighbours in $A$.

On a surviving support of order $t$ and excess $e'$, have each internal eight designate all eight neighbours, and each nine designate four forcing neighbours, as in StrongerDeletion. There are at least $8t-4e'$ designations. For $e'\le34$ this exceeds $2t$ because $t\ge24$. Some vertex has at least three designations. Deleting that vertex forces at least four losses, hence would leave excess at most $34-22=12$ if any witness survived. This is impossible. For $e'\le46$ there is at least one designation. Deleting its recipient forces at least two losses, leaving excess at most $46-14=32$ if a witness survives. Hence at most two deletions suffice. Use
$$
j_x=0\ (E_x<14),\qquad j_x=1\ (14\le E_x\le34),\qquad j_x=2\ (35\le E_x\le46).
$$
The all-high inequality of Order67Lower30 now uses $P_x=\min_{0\le i\le j_x}(4T_{12}(66-d_x-i)+16i)$.

At $e=36,38$ apply the first-deletion refinement of All31Simple with 32 in place of 31. Use its width improvement only for $E_x<22$. Any surviving support then disappears on deleting any live vertex, since the least positive drop is eight. We may choose one maximizing the width lost. With $\delta_v=(5-b_v)[v\in A]$ and $D_x=D+\sum_{v\sim x}(r_v-\delta_v)$, six times that loss is at least $6\cdot16+127-D_x$. Thus in six times the minimum defining $P_x$ add $127$ to terms with $i>0$ and $E_x<22$, then subtract $D_x$ for every root. This is valid also for $i=0$ since $D_x\ge0$. Summation is exactly the earlier one. No high-root inequality is needed above 46.

## 3. Exterior selections at 22, 24 and 26

The debt certificate excludes $D\ge e+8$ throughout this range. Consequently the number of marked crossings is at most seven. For every remaining triple $(T,e,D)$ the computed $L$ is at most 678. The recurrence certifies a deletion sequence whose shifted costs plus terminal loss sum to at most $L$. After the first deletion a surviving support has excess at most 18, so at most two deletions are needed. The checker verifies that twice the minimum shifted cost plus the second terminal loss exceeds 678. Accordingly the certified first deletion already destroys every witness. Its parameters satisfy
$$
546+102y-58q=12+29(16+4y-2q)+14(5-y)\le L,
$$
where 12 is the first terminal loss.

Use the three exterior selections of Order67Lower32, with the same $Q$ and $\Phi$. There are $35-T$ inactive lows. Their initial surplus is at most two at $T=24$, and zero otherwise. The deleted vertex may now have marked crossings. Construct the interior comparison on its surviving active vertices, then use only the remaining crossings. At most seven remain. The triangle-free conflict graph is bipartite for at most four crossings. For five through seven the prior single-selection check gives at most one extra copy across the two comparisons. Thus $[D\ge e+5]$ still bounds this surcharge.

The deletion costs at least $36-4y+2q$ width and loses at most $14(5-y)$ high degree penalty in each comparison. The order-66 arithmetic in Order67Lower32 consequently replaces its constant 546 by at most $546+102y-58q\le L$. Use no extra saving from the choice of bare neighbours. With $j_v=h_v-a_v$ on the exterior $O$, $M$ its marked edge count, and $M_{HH}$ its high-high marked edge count, the resulting necessary score is
$$
87W-58M+14M_{HH}+232[T=24]+174[D\ge e+5]+3L
+\sum_{v\text{ high}}\big(116Q(j_v)-\Phi(b_v,j_v)\big)\ge87\cdot1336.
$$
The earlier weighted score is retained as a separate inequality on the same columns.

## 4. Exact checks

Run **python3 -B Upper32.py** with assertions enabled, a C++17 compiler named g++, and Order67Lower30 under Order67Lower32/Order67Excess16. The exterior comparison uses the prior finite lemmas of Order67Lower32, including the order-eleven and seven-spoke checks. Their replay remains separate. There are no new column families. The prior multiplicity caps and integer verifier apply directly. Each upper numerator includes the rounding allowance and has denominator $10^8$.

| Check | Excess | Upper numerator |
|---|---|---:|
| Full excess minus 104 | All | −68,857,238 |
| Debt at least $e+8$ | 22–26 | −87,410,682,530 |
| Exterior score | 22–26 | −19,701,365,995 |
| Weighted score | 28–30 | −24,413,025,975 |
| Weighted score | 32–34 | −45,262,238,067 |
| Weighted score with first deletion | 36–38 | −52,651,459,847 |
| Weighted score | 40–46 | −33,389,569,853 |
| Weighted score | 48–102 | −46,823,329,610 |
