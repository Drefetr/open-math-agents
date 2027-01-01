# How often can a fixed witness be reused?

[FixedWitnesses](FixedWitnesses.md) tests a common tip and its private neighbours. A stronger test is available on **any safe exterior selection**, even one much larger than the limit on the group size. It makes a fixed witness satisfy a condition on its own link. This bounds reuse per selection unless the fixed point has no link edge there. The latter exception can recur in at most two of many banks, up to a controlled list of fixed points.

## 1. A whole-selection test from small groups

Use a four-clique-free host of safe rank $C$. Safe sets exclude all original bare edges and triangles. A row consists of the fixed part $B$ and one end of each of $l$ disjoint adjacent pairs, the switches. Every row is safe. Let $T$ be their union. Take a common exterior $U$ as in [FixedWitnesses, Section 1](FixedWitnesses.md#1-the-family-and-a-common-exterior), with contact limit $A$ and group limit
$$
                                q\ge 2A+2.
$$
Thus each point in $U$ has at most $A$ neighbours in $T$, and the minimum number of omissions to admit any safe group of at most $q$ points of $U$ is the same on every row.

Orient a switch $(a,b)$. Take any safe $W\subseteq U$ and any edge $xy$ inside $W$ in the link of $a$. Exactly one end sees $b$, say $x$. Indeed a safe pair missing $b$ would save the forced omission of $a$ upon switching, and both ends seeing $b$ would make a four-clique.

**Whole-selection lemma.** There is a point
$$
 z\in B\cap N(b)\cap N(x)
$$
which misses $a$ and has **no blocker on**
$$
                      W_b(x)=(W-N(b))\cup\{x\}.                     \tag{1}
$$
A blocker is a bare neighbour or a pair completing a triangle. Consequently every edge of the link of $z$ inside $W$ has exactly one end seeing $b$, and **none of those edges uses $x$**. So $x$ is an isolate of the link of $z$ there. On every nontrivial connected component of this link, $b$ sees one shore of its bipartition.

**Proof.** Suppose every candidate in $B\cap N(b)\cap N(x)$ has a blocker on (1). Take one such blocker per candidate together with $x,y$ as a single group $X$. This is safe as a subset of $W$, and has size at most $2A+2$. In every other switch choose an end outside $N(b)\cap N(x)$, possible since the common neighbourhood is independent. Write $F_0$ for the selected row without the tested position.

Admitting $X$ with $a$ present costs one more than on $F_0$, since $a$ must go. But all candidates have to be omitted on $F_0$ already. So adding $b$ to the remaining row is free. It sees only $x$ of $X$, the contact is marked by $a$, and no retained point completes the triangle. This contradicts equal prices. The witness misses $a$ by four-clique-freeness. Each link edge at $z$ must meet $N(b)$ by (1) and cannot have both ends there by four-clique-freeness. As $x$ sees $b$, an edge at $z$ using $x$ would have its other end outside $N(b)$ and so lie inside (1), impossible.

**Strictness of the test.** Take exactly the edges of the triangles $abx,axy,bxz,axp,zuv,puv$. Use fixed points $p,z$, switch $a,b$ and exterior $W=\{x,y,u,v\}$. The only candidate for $xy$ is $z$, which misses the private neighbour $y$. Every proper subset of $W$ has equal price on both rows. But $u,v$ force both fixed points out and $x,y$ force $a$ out. The full prices are three and two. The checks verify all these claims, including four-clique-freeness. This control fails the full hypothesis, as intended.

## 2. A bound on reuse and a matching of fixed points

Choose one orientation $(a_i,b_i)$ per switch. In one safe $W\subseteq U$ call an index present if $a_i$ has a link edge inside $W$. Call $z\in B$ active if $z$ has a link edge inside $W$. For a present index choose one witnessing edge and a fixed point supplied by Section 1.

If an active $z$ is used, fix **any** edge $uv$ of its link inside $W$. For every index using it, exactly one of $u,v$ sees $b_i$. In particular the number of such indices is at most
$$
      |\{i:b_i\sim u\}|+|\{i:b_i\sim v\}|\le 2A.                   \tag{2}
$$
One can minimize over the link edges. Distinctness of the $b_i$ matters. If $z$ is used for several edges of one index we count that index once. The restriction is stronger when every vertex of the link has positive degree, since in that case there is no possible isolated $x$ and **no use at all**.

## 3. Preventing repeated inactive use

Write $d$ for the row deficit and $H$ for the maximum net payment as in [InternalWitnesses](InternalWitnesses.md). Fix the orientation and take disjoint safe banks $W_1,\dots,W_r$ in $U$ by the following rule. As soon as a fixed point has been inactive in three banks, forbid its entire neighbourhood in every subsequent bank. A point can thus serve as an **inactive** witness in at most three banks, since any use requires contact with $x$ inside the bank. There is no restriction on its load within one inactive bank.

Suppose the bank deficits are at most $d'$. Apply the internal witness theorem to the row $B\cup\{a_i\}$ and to every triple of banks. Outside at most
$$
                 E=348\binom r3(d+3d'+H)
$$
indices, each $a_i$ is present in all but two banks. For each present index in each bank prescribe any one link edge and choose a witness as in Section 1. Let $L_i$ be the **distinct** fixed points used for index $i$ over the banks. For any set $J$ of nonexceptional indices,
$$
         \sum_{i\in J}(r-2-3|L_i|)_+
          \ \le\ 2Ar\,\left|\bigcup_{i\in J}L_i^{\rm act}\right|,   \tag{3}
$$
where $L_i^{\rm act}$ records points used at least once while active. Indeed each summand bounds the active requests below, and (2) bounds their total per fixed point above.

In particular every nonexceptional position either uses more than $(r-4)/6$ distinct fixed witnesses, or admits at least $r/2$ active requests. All positions in the latter class can simultaneously be assigned actual active witnesses with load at most $4A$, by applying (3)'s counting argument to each subset and then Hall with $4A$ copies. This holds for arbitrary choices of witnesses, so a large menu cannot be claimed merely by listing interchangeable options.

If one such active witness $z$ is used for $h$ positions within a bank, take any edge in its bank link. One endpoint sees at least $\lceil h/2\rceil$ of the corresponding $b_i$. These $b_i$ are independent since they see $z$ and belong to a common safe row with $z$. Every one also has its own common tip $x$ isolated in that link. Thus even within the load bound, concentrated use requires both an edge and isolates at the same fixed point.

## 4. The adaptive rule at Ramsey order

Take $n>M(C)$ at the least failing cap, with the [exchange family](InternalWitnesses.md#6-turning-the-reservations-into-simultaneous-exchanges) for $H\le C^{1-\epsilon}$, $0<\epsilon<1/2$ fixed. We can arrange in **either branch** that
$$
     r=\lfloor(\log_2\log C)/8\rfloor,\qquad E=o(l),\qquad
                         A=C^{o(1)}.                              \tag{4}
$$
Natural logs are used except for the indicated base two. This is an asymptotic assertion. Choose the allowed threshold $L=C\exp(-\sqrt{\log C})$. With $t=\log C$, the first branch has $l\ge L$ and $d=O(C^{1-\epsilon})$. The second has $l=\Omega(C)$ and $d=O(L)$. Choose the fresh comparison $R$ after removing $T$ as in FixedWitnesses, with $d_R=O(\sqrt{C\log C})$. Put $g=t^{3/4}$ in the first branch and $g=t^{3/8}$ in the second. Then $d+d_R+H\le C e^{-4g}$ eventually. Take $A=\lceil e^g\rceil$, $q=2A+2$. By [FixedWitnesses, equation (2)](FixedWitnesses.md#1-the-family-and-a-common-exterior) the initial exterior misses $O(C^2 e^{-g})$ points.

At each step take an intrinsic maximum in the still permitted exterior. A positive deficit $b$ after $k$ deletions satisfies $M(b)<k$ by smaller-cap comparison and disjoint union. Thus $b=O(\sqrt{k\log(k+2)})$ by [Ramsey growth](RankLoss.md). Let $f_j$ be the maximum of $e^{-g}$ and the first $j$ bank deficits divided by $C$, with $f_0=e^{-g}$. Before the next choice at most $O(r^3 C f_j)$ fixed points have been inactive three times, by the same triple bound on the row. Each costs at most $C$ deleted neighbours. Including the initial loss and at most $rC$ bank points gives
$$
       k\le O(r^3 C^2 f_j),\qquad
       f_{j+1}\le t^2\sqrt{f_j}
$$
for large $C$. Consequently $f_r\le t^4\exp(-g/2^r)$. This bound at each intermediate step is $o(1/t)$, so the exterior remains nonempty by Ramsey growth. In the first branch $g/2^r\ge t^{5/8}$, and in the second it is at least $t^{1/4}$. Hence $r^3 C f_r=o(l)$ in both cases, proving (4).

## 5. Limitation

This controls active reuse and the number of banks allowing inactive reuse. It does not bound the number of positions served in a single inactive bank. Even in the active case the permitted load grows, and the fixed part of the family may still be large. No order gain follows here.

[Checks](safe_witnesses.py) distinguish private-neighbour tests from whole-bank tests and exercise reuse accounting.
