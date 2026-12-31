# Exact switches and supported squares

[ContactOwnership](ContactOwnership.md) produced opposing clauses whose actual witnesses might need unrelated assignments. Here we cover the assignment cube by **exact excess events**. The opposing witness can be taken on the same one- or two-dimensional face. On a two-dimensional face there is only one exception to a one-bit switch. It requires two contacts contested by the same pair of sites and four further supports.

## 1. Setup and conclusion

Use the cleaned template of ContactOwnership, with old remainder $R$ of order $n-k$ and safe rank at most $C-a$, $a\ge1$. A safe set avoids bare edges and triangles. There are $m'$ sites with surplus $p=m'-k>0$, in a triangle-free template of independence number at most $b$. Site $i$ starts with row $N_R(y_i)$. At each old point $x$ its users induce a matching and isolates. Isolates keep it. A bit $(x,ij)$ gives it to exactly one endpoint of the corresponding matching edge. Write $D_*$ for the number of bits, $P$ for the union of starting rows, and $L\ge1$ for a bound on users per point.

An **event** $E=(U,J)$ specifies a safe old set of depth $d=C-|U|<b$ and an independent set of $d+1$ sites. It holds at an assignment precisely if $U\cup J$ is safe in that output. All comparisons below concern actual events. At a selected site $i$ write $K$ for its final row. Its exact test is
$$
 K\cap U\text{ is independent},\qquad
 \text{each }x\in K\cap U\text{ has a neighbour in }K.             \tag{1}
$$
Indeed site edges are bare and distinct adjacent sites have disjoint rows. An old bare edge acquires no support. Check (1) separately at each selected site.

A **switch** compares adjacent assignments. One event holds only on the first of the two and another holds only on the second. Other excesses may persist. The switch is directed towards $i$ if giving $x$ to $i$ kills the first event at $i$, with $x\in U$. A **square** is the alternative in Section 2.

Use independent fair bits and the same expensive threshold as in ContactOwnership. An original blocker for $i$ on $U$ is an old bare neighbour in $U$ or a pair of adjacent neighbours in $U$. Write $\mu(U)$ for the expected number of sites retaining no complete original blocker. Restrict attention to old sets occurring in some event that holds somewhere. Fix $0<\epsilon<1$. Call $U$ expensive if $\mu(U)>(1-\epsilon)(d+1)$.

**Theorem.** At maximum order $n=L(C)$, either hitting all expensive old sets requires at least $\lceil p/2\rceil$ vertices, or there are at least $\lceil p/6\rceil$ bits $(x,ij)$ disjoint in old point and both sites with the following property. For each such bit, choose a direction towards $i$ and a depth $d$. There are at least
$$
              \frac{\exp(\epsilon^2(d+1)/8)}{2bD_*}                \tag{2}
$$
cheap old traces $U\cap P$ of that depth, pairwise separated by more than $\lfloor\epsilon(d+1)/(2L)\rfloor$ in symmetric difference. Each has an actual event using $i$ and containing $x$ in its old part. It participates in a directed switch on this bit or a supported square involving this bit and another bit **on the same template edge**. For $D_*=0$ only the transversal alternative is possible.

The assignments can differ between traces. Within each comparison every other ownership decision is fixed. The result is about the original installed graphs. A comparison need not remain valid after physically deleting its supporting vertices.

## 2. The local face lemma

Take an inclusion-minimal cover of a cube of free bits by exact events. Some bits may already be fixed. Each event $E$ has a private assignment $\omega$ at which no other member of this cover holds. Suppose site $i\in J$ has an original blocker on $U$ and each missing point of this blocker is available to $i$ by flipping its own free bit.

If giving any single missing point of the blocker to $i$ kills $E$, we have a switch. The cover provides a new event at that neighbour, absent at $\omega$. Otherwise the blocker must be a pair $x,y$ with **both** missing. Giving both to $i$ kills $E$. Denote the four corners by $00,10,01,11$, where a one means the corresponding contact was given to $i$. Take any cover event $E'=(U',J')$ holding at $11$. It fails at $00$. If it fails at an intermediate corner, that corner and $11$ give a switch.

It remains that $E$ holds at all corners except $11$, and $E'$ at all except $00$. The following assertions are forced.

* Both bits are on the same edge $ij$. The second event uses $j$, and $x,y\in U\cap U'$.
* Write $K_i^0,K_j^0$ for the fixed parts of the two rows excluding $x,y$. For each $z\in\{x,y\}$ there is a neighbour of $z$ in $K_i^0-U$ and one in $K_j^0-U'$. These four supporting points are distinct.
* In particular $xy$ is an edge in $R[N_R(y_i)\cap N_R(y_j)]$. When the labels differ, they are nonadjacent by four-clique exclusion.

**Proof.** If $E'$ uses $i$, it cannot use either opponent. Only $i$ can change its test. At $00$ it must have a selected retained point with no row neighbour, since gaining contacts cannot remove an internal selected edge. Both $x$ and $y$ separately repair this same isolation. The point, $x,y$ form a triangle in the link of $y_i$, impossible.

Otherwise only losing sites can change their tests in $E'$. A site failing at $00$ must be affected by both flips, since either alone repairs the whole event. Thus the opponents coincide at some $j\in J'$. Removing contacts cannot repair an isolated selected point unless that very point is removed. Two distinct single removals cannot both do this. Hence there is a selected row edge at $00$, and each removal meets it, forcing that edge to be $xy$. At each intermediate corner the single one of $x,y$ retained by each site needs a support by (1), outside the respective old selection. Within either row no point sees both $x,y$ by link triangle-freeness. Across the two rows disjointness supplies the remaining distinction.

In a one-bit switch the new event either uses $j$ and benefits from losing $x\in U'$, or uses $i$ and benefits from gaining $x\notin U'$ as support for a formerly isolated selected contact. These are exhaustive by (1). The latter case need not demand the opposite endpoint as owner on behalf of a selected $j$.

## 3. Repeating the argument at Ramsey order

Hit all expensive old selections with fewer than $p/2$ old vertices if possible. Mark these vertices paid. At each round while fewer than $p$ total vertices are paid, **fix every bit between a paid and an unpaid site in favour of the unpaid site**. Fix bits between paid sites arbitrarily. Use all other bits freely, even at paid old points. This restriction prevents the same opponent from serving in later rounds.

Every assignment on this face gives an exact excess avoiding paid vertices. Indeed physically deleting the paid vertices would still leave order above $n$, so there is a safe $(C+1)$-set after deletion. Intrinsic safety after deletion implies safety before it. Thus the exact events avoiding the payment cover the face. Keep an inclusion-minimal subcover. All its events are cheap.

Each such event has at least $\epsilon(d+1)$ sites with original blockers, since sites without blockers always contribute one to $\mu(U)$. At a private assignment, every missing blocker contact of a selected site is on a free bit by the fixing rule. The face lemma therefore applies to **every** original blocker at those sites. In particular the cover cannot exist with no free bits. Assign to each event one directed bit supplied by the lemma, choosing a bit from the square in the exceptional case.

To count traces, use the uniform measure on this face. Conditional expected potential openness summed over **unpaid sites only** is at most the original $\mu(U)$. All incident fixed decisions give those sites more contacts, which can only preserve more original blockers. The exact isolation test need not be monotone. For potential openness the inequality
$$
 \Pr(\text{at least }(1-\epsilon/2)(d+1)\text{ unpaid sites retain no blocker})
       \le \exp(-\epsilon^2(d+1)/8)
$$
follows as in [the concentration proof](ContactOwnership.md#3-a-concentration-bound-independent-of-template-degree). In brief, products of the indicators have expectation bounded by the product of their means, by integrating each free bit on which the two endpoint factors are oppositely monotone. Expanding the exponential moment then gives the ordinary upper tail bound.

Group the minimal cover by direction, bit and depth. In each group take a maximal separated packing at the stated radius. Every event is covered by a ball, and changing one trace point affects at most $L$ tests. Thus when the event holds, the ball centre reaches the displayed threshold. Summing over all centres gives at least one. There are at most $2bD_*$ groups, proving (2) for some group. Charge $x,i,j$ and repeat. The next selected bit uses two unpaid sites and an old point in an avoiding event. This proves disjointness and the round count.

## 4. What the square costs and how to break it

If the fixed parts $K_i^0,K_j^0$ have no four supports as above, the switch is already within the binary installation. In particular this holds if the common starting neighbours of adjacent sites always induce an edgeless graph. For a general square there is still an exact one-contact comparison if arbitrary subrows are allowed.

Keep the transition $00$ to $10$, but discard the fixed row at $i$ in **both** outputs. Use just the empty row at $i$ before the transfer and $\{x\}$ afterwards. No other site changes its fixed contacts. Now $E$ holds before and fails afterwards by bareness of $ix$. The comparison for $E'$ is unchanged since it uses $j$ and omits $i$. Old bare edges and the old triangle list are unchanged and site edges stay bare. This last comparison leaves the full ownership class and can introduce other excesses. It is not a descent proof.

A square really can occur on a fixed face. Start with edge $xy$ and two tips $u,v$. For each $w\in\{u,v\}$ and $z\in\{x,y\}$ add a fresh point adjacent precisely to $w,z$. Use adjacent sites labelled $u,v$. Only $x,y$ are contested. Use old part $\{x,y\}$ for both tests and select just the respective site. Its retained single contact is supported by its private point, while taking both contacts closes the site. This gives the two complementary three-corner patterns. To see the same example with actual excess size and positive old deficit, take $C$ one above the old rank and append $C-2$ isolated sites with empty rows to both selections (use an isolated old label added before computing the rank). The two events alone form an inclusion-minimal cover of this two-bit cube. Other events may also occur. This local control does not claim cheapness or Ramsey order.

[Checks](exact_switches.py) exercise the corner patterns and the comparison with thinned rows. The open issue is whether the high-mean transversal or the repeated exchanges can be excluded at maximum order. These are symbolic paper results.
