# Simultaneous arrivals on an erasure witness

**Result.** The completion problem has a single Tutte certificate. In a minimum-marked first failure, a minimal failed request forces a small separator of the graph with all edges inside the top suppressed. In particular **every safe exterior set of size $d$ arrives simultaneously** if that graph has vertex connectivity at least $3d$ in odd order, or $3d+2$ in even order. In even order $3d-1$ suffices if an erased endpoint sees the requested set. The bounds are sufficient. A connected family below Ramsey order shows that Hall and the individual outward prescriptions do not suffice on their own.

## 1. Exactly what needs completion

Use the [outward matching setting](RegionExchanges.md). One four-clique-free graph $G$ has safe cap $C$. Safety excludes original bare edges and triangles. Fix an edge $uv$ and a set $W$ of size $C+1$ safe after erasing that mark. Write $T=W-u$ and $O=V(G)-W$. The top $T$ is originally safe. Take any originally safe $Y\subseteq O$. For $P\subseteq Y$ the set
$$
                       (T-N_G(P))\cup P
$$
is safe since there is no edge between its two parts. Hence $|N_G(P)\cap T|\ge |P|$. All of $Y$ can be matched into $T$ by Hall, with no assertion yet about completion.

Delete the singleton $u$ in odd order, and in either parity suppress all edges within $W$ and all edges within $O$ incident to $Y$. Call the resulting even graph $K$. **A perfect matching in $K$ is equivalent to an outward pairing whose selected region contains $Y$.** All matched witness vertices must go out, and the only possible partners for $Y$ are witness vertices. Conversely any such pairing avoids the suppressed edges. This is existence of some assignment of partners. Forcing a particular injection is a different test. Tutte gives the exact negative certificate $o(K-S)\ge |S|+2$, where $o$ counts odd components.

There is a useful intermediate conclusion. Whenever an outward pairing exists without requests, there is a matching in $K$ covering the witness side and all of $Y$, possibly leaving unmatched vertices elsewhere in $O$. Indeed retain the witness-to-exterior edges of that pairing, then compare them with the Hall injection in the same bipartite graph. From each request missed by the former follow its alternating path, starting with the injection. Every witness vertex is matched by the former, so the path ends at a nonrequested exterior vertex. Flip all these disjoint paths. Thus the remaining issue is perfect pairing of the leftover exterior, not simultaneous saturation of the mandatory vertices.

## 2. One cut for a minimal failure

For the rank argument use the following anchored form. In odd order put $D=\{u\}$. In even order prescribe any $uy_0$ with $y_0\in O$ and put $D=\{u,y_0\}$. Such a neighbour exists by [the exterior degree bound](RegionExchanges.md#3-prescribing-an-outward-pair-on-a-full-witness). In the even case we have already delivered $y_0$ if requested. Put $p=|D|$. Write $J_T=G-E(G[T])$ and $R=V(G)-(T\cup D)$. On $J_T-D$ suppress the edges inside $R$ incident to the remaining requests. Denote the resulting graph for request set $L$ by $K_L$. At first-failure order $K_\varnothing$ has a perfect matching by the outward theorem. Anchoring in even order gives a stronger target. Failure at just one anchor does not prove failure of the unanchored test in section 1.

If completion fails, take an inclusion-minimal failed $L\subseteq Y-D$, of size $m\ge1$. Take an inclusion-maximal violating set $S$ of $K_L$ and put $s=|S|$. Then the following conclusions hold together.

1. **There are exactly $s+2$ components after deleting $S$, all odd and factor-critical** (deleting any one vertex from a component leaves a perfect matching in it). Every request is outside $S$.
2. For each $y\in L$, a matching delivering $L-y$ must use a restored edge $yz$ to $z\in R-L$ in a different component of this same cut. It pairs the vertices of $S$ to distinct other components, one apiece. The remaining vertices within each component are paired internally.
3. If $h$ components consist of a single request, their entire neighbourhood in $T$ is contained in $S$. Thus $h\le |S\cap T|$ by Hall. The remaining $k=s+2-h$ components each retain a vertex after deleting $L$, and $k\ge2$.

For the proof, undoing one request restores only edges at that vertex. A perfect matching can use at most one, and can serve at most two odd components with that edge in addition to the $s$ components served by the cut vertices. Equality is compulsory, proving the count and crossing assertions. An even component would allow enlarging $S$ by one vertex and gaining at least one odd component. If an odd component $F$ is not factor-critical, take $x$ such that $F-x$ has no perfect matching. A Tutte set $Z$ there gives at least $|Z|+2$ odd components. Adding $Z+x$ to $S$ preserves violation, again impossible. Finally $L$ has no internal edge in $K_L$, so a component contained in $L$ is a singleton.

This argument also gives the structural assertions directly for the unanchored $K$ of section 1 after minimizing the request, with the full witness side in even order. The estimates below use the anchored cut.

## 3. Ramsey order bounds the same cut

Assume now a minimum-marked first failure at $n=M(C)+1$, $M(c)=R(3,c+1)-1$. Delete $D,S,L$ in the original matching graph $J_T$. This leaves exactly the graph obtained by deleting $L$ from $K_L-S$. Keep the $k$ nonempty remnants $X_i$ grouped by their components **before** removing $L$, even if some split. Put $a_i$ equal to their ambient safe ranks with witnesses frozen in $G$.

Every original forbidden set on the remaining vertices is connected in $J_T$, since $T$ is safe. Thus $\sum_i a_i\le C$. In particular every rank is below $C$ and $|X_i|\le M(a_i)$ by smaller-cap comparison. There is a crucial saving at rank one:
$$
                          a_i=1\ \Longrightarrow\ |X_i|=1.
$$
Otherwise $X_i$ is a bare edge, since $M(1)=2$. At most one end belongs to $T$. The old odd component must have contained a request, whose only remaining neighbours in that component can be in $X_i\cap T$. This gives degree at most one in a nonsingleton factor-critical component, impossible.

Consequently
$$
                         \sum_i |X_i|\le M(C)-3(k-1).                  \tag{1}
$$
Indeed if some $a_i\ge3$ start with a largest piece. The [ordinary merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) pays at least three per further piece of rank at least two, and at least two plus the saved vertex at rank one. If all ranks are at most two, $|X_i|+3\le4a_i$. Here $M(C)\ge4C$ follows from the inherited $C\ge13$, the 13-vertex circulant at rank four, two ordinary merges giving $M(8)\ge31$ and $M(12)\ge49$, then the four-point step.

Using $s=k+h-2$ and $n=M(C)+1$ in (1) now gives
$$
              2k\le m+h+p,\qquad
              |D\cup S\cup L|=p+s+m\le
                   \left\lfloor {3(m+h+p)\over2}\right\rfloor-2.     \tag{2}
$$
This is a genuine separator of $J_T$ because $k\ge2$. Since $h\le m$, the connectivity $\kappa(J_T)$ is at most $3m-1$ for $p=1$ and $3m+1$ for $p=2$. Taking the contrapositive proves the stated simultaneous-arrival theorem. For the improved even bound choose $y_0\in Y$ adjacent to $u$, so $m\le d-1$. If using the other erased endpoint, recompute $T$ and its connectivity accordingly. Empty remaining requests already succeed.

The isolated requests matter. For example if $h=s$, those requests have neighbourhood of size exactly $h$ in $T$ and replace it to give another top. If $h=0$, (2) gives the smaller bound $\lfloor3(m+p)/2\rfloor-2$. These statements use one obstruction with all its requested vertices present. Connectivity of $G$ alone cannot be substituted for connectivity of $J_T$ in this deduction.

## 4. Hall and every individual outward edge can coexist with failure

Here is an original-cap control. Start with the [twelve-vertex module](forced_shores.py) on labels 0 through 11 of safe rank six. Add a pentagon in cyclic order 12 through 16. Add the six contacts from $1,2,3,4,5,7$ respectively to $13,15,13,15,16,13$. They are bare. At $u=0,v=1$ use
$$
                W_0=\{0,1,2,3,4,5,7,12,14\}.
$$
This is safe after erasure. Its deletion of 0 gives a top of size eight, attaining the sum of the two separate caps. With 0 unmatched all outward edges from this top extend, as verified by the 45 pairings covering all 27 outward edges on the fixed base.

Attach any positive number $j$ of copies of the eight-cycle with opposite chords, using local labels 0 through 7 in cyclic order. In each add the local top $\{0,2,5\}$ to the witness. Join local 3 and 6 to both base vertices 6 and 8. These contacts are bare since each of the two groups is independent. The resulting graph is connected and four-clique-free, has order $17+8j$ and actual cap $8+3j$. The old separate caps sum to this value and the enlarged witness minus the original 0 attains it. No added edge spoils safety after the erasure. The links from these copies to the base join exterior vertices. Every outward edge still extends separately by adjoining matchings of the individual blocks.

Request local $Y=\{3,6\}$ in one copy. This is safe and has distinct partners 2 and 5. Suppression removes every link from this copy to the base. Deleting its three top vertices leaves five isolated odd components there, since every edge within its exterior touched a request. Hence $5>3$ certifies impossibility. Each single request is possible. This is a barrier to using Hall and individual freedom alone. The example is below Ramsey order by disjoint pentagons and edges and is not a candidate first failure.

## 5. Remaining gap

[Checks](simultaneous_arrivals.py) verify the base, outward prescriptions, and the common cut in the construction. The general arguments are paper proofs. They do not force the connectivity hypothesis for all safe $Y$, nor rule out the bounded cuts in (2). The unrestricted simultaneous-arrival question remains open.
