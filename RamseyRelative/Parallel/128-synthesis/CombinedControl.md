# Combined transfer and return test ? paused

**Outcome.** The bounded falsification attempt produced neither a qualifying family nor a transfer-or-return theorem. The [previous construction](ErasureRows.md) fails the pool screen and admits a repair. The fixed module below has genuine erasure witnesses but fails the deficit test. No cap census was run. This closes the experiment with the question open.

## What qualifies

Use one finite simple four-clique-free graph $G$ of order $n$. Compute the actual cap $C$ by excluding its bare edges and triangles. Put $M(c)=R(3,c+1)-1$, $\ell=M(C)+1-n$ and $\Delta_d=M(C)-M(C-d)$. For a control require the **unshifted** [pool screens](PoolTransfers.md) of a first failure. For every safe $S$ and every nonempty independent $P\subseteq S$ require
$$
                  |P|+|N_G(P)\setminus S|\ge\Delta_{|P|}+1.
$$
Taking $S=P$ includes closed neighbourhoods. Checking inclusion-maximal safe sets suffices by enlargement. Checking only maximum sets misses the obligation for selections that cannot extend to a top.

For a maximum $S$ let $k=C-\alpha(G[S])$. A largest independent subset has size $C-k$, and at most $n-C$ neighbours outside $S$. Thus
$$
             M(C)-M(k)+1\le n-k,\qquad \ell\le M(k)-k.
$$
This applies to **every** top. An independent top excludes any positive deficit. A top with $k=1$ allows at most one unit. In particular, padding a template while keeping a bounded vertex cover of some top cannot accommodate unbounded deficit. This is a rejection test, never a substitute for the remaining screens.

Require every marked edge $uv$ to have a $(C+1)$-set $W$ safe in the actual $G-uv$. Recompute support after erasure. For every orientation take $T=W-v$, $a=u$ and every tip $b\in W$ on $uv$. A disjoint independent pair of rows at $a,b$ preserving the prescribed contacts inside $T$ and hitting the same exterior tops is a repair, regardless of how many contacts moved. The [batch and rescue tests](PoolTransfers.md) seek such rows. We also allow replacing the entire cut by bare contacts while keeping both induced shores. A successful construction of either kind defeats the control. The two tests differ because the pair move may keep crossing triangles elsewhere.

## Why the attempted shortcuts failed

* In the attached blocks, a side of size $d$ costs $2d+1$, already affordable by disjoint pentagons and edges. More generally, even a triangle-free piece of order $M(d)$ and independence $d$ fails if its outside boundary has size at most $\Delta_d-M(d)$. Take its largest independent set and count the whole piece and boundary once.
* In the [twelve-vertex module](forced_shores.py) the cap is six. The top on $0,1,2,3,4,7$ contains the independent triple $0,2,4$. The top test fails even using just $M(6)\ge18$ and $M(3)\le8$. For the former take the 13-vertex circulant and pentagon checked in [pool transfers](pool_transfers.py). For the latter, a triangle-free graph on nine vertices with independence at most three would have all degrees three. Indeed each neighbourhood has size at most three and six non-neighbours would contain an independent triple by the elementary six-vertex Ramsey argument. The degree sum would be odd.
* Duplicating marked vertices runs into erasure witnesses even without the order requirement. Suppose an independent class has identical nonempty sets of marked neighbours. Write $B_x$ for the bare neighbours of member $x$. In a witness erasing $xy$, take a triangle $xyt$ in the witness. Every other member $x'$ lies outside it because $x'yt$ would survive. The top $W-y$ avoids $B_x$. Adding $x'$ cannot create a triangle since replacing it by $x$ would already give one. Hence this one top must meet every $B_{x'}-B_x$. Varying $x$ shows the bare neighbourhoods are pairwise incomparable. This rules out exact twins and nested attachments.

## What the screens do not buy

A below-order control does not inherit the unshifted induction argument of [sections 4 and 6](PoolTransfers.md#4-forcing-specified-receipts-at-ramsey-order). To force the prescribed intersection by the same smaller-cap comparison one needs
$$
                    |D_P\cup Z|+\ell\le\Delta_{p+1},
$$
since the remaining order must exceed $M(C-p-1)$. The same shift applies to the two-row deletion. A control can instead test the actual surviving selections directly.

The proof attempt broke at simultaneous coverage. Partial intersections supply exchange partners. Neighbour expansion need not locate the alternative partners inside the very selections needing rescue. Full intersections give no missing column for that matching, and both rows must remain independent and disjoint in one output. We found no argument bridging these requirements and no example surviving the combined test. No new order threshold or Lean result is claimed.

## Reproducible scope

[combined_control.py](combined_control.py) supplies an exponential verifier for one small input. Call **check(v, g, m)** with vertices, edges as two-element frozensets, and externally established exact $M(i)$ values from zero through the actual cap. The routine sanity-checks the table but does not certify its values. It stops at the first escape. Otherwise it exhausts legal two-site outputs and whole bare cuts on the deduplicated witnesses, checking output ranks directly. This covers simultaneous replacements without assuming a particular transfer path. A pass would not establish minimum markedness or exclude other reductions.

Run **python -B combined_control.py** for unit fixtures only. The triangle checks support loss after erasure. The twelve-vertex module gives 960 distinct oriented triples $(T,a,b)$. The six-vertex plateau checks a whole-cut repair. Individual gates are exercised even on fixtures rejected earlier. The case count is not a count of eligible controls.
