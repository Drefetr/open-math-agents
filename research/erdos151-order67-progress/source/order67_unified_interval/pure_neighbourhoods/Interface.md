# Agent 3 · Pure neighbourhood bounds for Agents 4 and 6

For any pure thirteen $x$, put $S=N(x)$, let $\ell$ count its low neighbours and let $c_z$ count bare contacts of an outsider $z$ into $S$. Exclude $x$ itself from the outsiders. [AnchorDemand.md](AnchorDemand.md) proves

$$
\ell\le4,\qquad \sum_{z}\min(3,c_z)\ge99+\gamma_\ell,\qquad
\sum_{v\in S}b_v\ge112+\gamma_\ell+\sum_z(c_z-3)_+.
$$

Here $(\gamma_0,\ldots,\gamma_4)=(0,0,1,3,3)$. This uses neither the reduction nor a critical-order bound. The new low cap changes the maximum active contribution $2(b-9)_+p$ from 40 to 32 at a thirteen, where $p=|N(x)\cap A|$. Keep the previous cap-two floor 93 when using four-unit contact clipping. The floor 99 counts up to **three** bare contacts per outsider.

For a family $P$ of pure thirteens let $s_v=|N(v)\cap P|$. Write $r_v$ for the number of bare neighbours in any target set $T$ disjoint from $P$. Then

$$
2\sum_{x\in P} (|T|-r_x)\le\sum_v s_v(r_v+[r_v>0]).
$$

Count bare two-step paths, allowing at most one private user per anchor at each root. This applies to all lows, to actives alone and to the entire complement of $P$. All three inequalities hold simultaneously. The right side uses the same $s_v$ and the actual bare incidences in each case.
