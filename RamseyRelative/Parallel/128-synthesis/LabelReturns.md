# Returning labels inside an actual excess

[MatchedOverlay](MatchedOverlay.md) decoded a safe selection in the old graph. We can instead replace sites **inside the installed graph**. This forces strict expansion for every group of insertable labels. A choice of at most one permitted neighbour per site then eliminates this whole type of obstruction. The cost depends on simultaneous triangle contacts at both ends of a template edge.

## 1. Strict expansion in one excess

Use the installation of MatchedOverlay. The four-clique-free old graph $R$ has order $n-k$ and safe rank at most $C-a$ with $a>0$. Safety excludes bare edges and triangles. Sites with distinct labels $y_i$ carry both the induced label graph $B$ and a triangle-free template $Q$, edge-disjoint with no triangle using a template edge. Site $i$ starts with all neighbours of $y_i$. At each old point retain an independent set of users in $Q$ including every isolate. Write $K_i$ for the retained row. Template edges are bare. No contact to a sampled label can be lost, and no old bare edge gains support.

We may exclude old points and sites, excluding the site too whenever its label is excluded. Test safety **before** physical deletion, using only selections avoiding the exclusions. If there is an excess, choose an avoiding safe $(C+1)$-set $U\cup J$ with the fewest sites. Here $U$ is old, $J$ is independent in $Q$, and $j=|J|=C+1-|U|$. Define
$$
 A=\{i\in J:y_i\notin U,\ U\cup\{y_i\}\text{ is safe in }R\}.
$$
For $i\in A$ draw arcs to the sites
$$
 D_i=\{h\in J-\{i\}:ih\in B,\quad
       \exists x\in U\cap K_h\cap (N_R(y_i)-K_i)\}.
$$
Every arc records an old triangle $y_i y_h x$ broken by losing $x$ at $i$.

**Theorem.** For every nonempty $I\subseteq A$ with $U\cup y(I)$ safe in $R$,
$$
              D(I)=\bigcup_{i\in I}D_i\subseteq J-I,\qquad
                         |D(I)|\ge |I|+1.                       \tag{1}
$$
In particular each individually insertable label needs two distinct other selected sites. One lost contact may serve both.

**Proof.** An arc within $I$ contradicts safety with $U$. Insert all labels of $I$ as old vertices, initially leaving **their own copies** in place. Check every new forbidden clique.

* Among old vertices safety holds by hypothesis. Between an inserted label $y_i$ and another selected site $h$ an edge requires $ih\in B$. The selected edge $ih$ was supported. Its tip still supports $y_i h$ in the installed graph. An old tip sees $y_i$ by the row rule, and a site tip retains its contact to $y_i$ since no triangle uses $Q$ and sampled labels lose no contacts. The own copy is nonadjacent.
* A triangle with three distinct indices among inserted labels and selected sites would already occur among the selected sites by $B$. Repeated indices cannot form a triangle.
* A triangle $y_i x h$ with $x\in U$ needs $x\in K_h$ and $ih\in B$. Then $x\notin K_i$ by safety of $U\cup J$. These triangles are precisely the recorded obstructions.

Thus removing $D(I)$ suffices. If its size is at most $|I|$, discard further sites to remove exactly $|I|$ sites in total. This gives an avoiding excess with fewer sites. All supports used in this proof are in the same installed graph, regardless of which vertices were selected. This proves (1).

## 2. Choosing the ownership

Before seeing an excess, allow each site $i$ one neighbour $f(i)$ in $B$, or none. For each user $i$ of $x$, set
$$
 H_i(x)=\{h:ih\in B,\ x\in N_R(y_h)\}.
$$
Call $i$ required at $x$ if $H_i(x)$ contains an index other than the allowed one. Let $Z_f$ be the old points at which two required users are adjacent in $Q$. These points cannot be sampled labels, since their user graphs have no template edge. At all other points retain the required users and all isolates, extending to any independent set containing them. At $Z_f$ use any legal choice and pay for those old points once.

In a minimum-site avoiding excess, every arc at $i$ must point to $f(i)$, contradicting (1) for $I=\{i\}$ if $A$ is nonempty. Thus **all selected sites are repeats or have an actual old blocker on $U$**. No blocker using another site is needed. The choice of $f$ may depend on the entire sample.

For a fixed proposed payment $Z$, feasibility of the rule outside $Z$ is just a Boolean formula with clauses of size at most two. Use variables $p_{ih}$ for allowing $h$ at $i$, forbid two true variables at one site, and for each template edge $il$ whose ends use $x\notin Z$ impose
$$
                  p_{ih}\lor p_{lt}\qquad
               (h\in H_i(x),\ t\in H_l(x)).
$$
These clauses say that the two users cannot both be required. Each unsatisfiable subsystem must lose some actual point supporting a positive clause, with all clauses at that point removed together. The condition suffices for the stated ownership rule. Other installations might still succeed.

## 3. A recovery criterion on the original old part

Additionally pay for every point $x$ where the user graph has at least two template edges. Let $Z$ be the union of this payment with $Z_f$. No point of $Z$ is a sampled label. On the surviving points use exactly one owner per contested pair, respecting required users. Every lost point now has just one losing site.

For each old safe $U$ avoiding $Z$, of depth $d=C-|U|<\alpha(Q)$, form a site list $P_U$ as follows.

* Include sites whose label is in $U$.
* For every other site require at least one old blocker on $U$ (a bare neighbour of its label or an adjacent pair of neighbours), and require that every such blocker misses a row contact. One may also require the exact isolated-point and triangle tests for the retained row.

If the installation has $m>k+|Z|$ sites and
$$
                         \alpha(Q[P_U])\le d                     \tag{2}
$$
for every such $U$, it gives an order gain above $n$. Indeed an avoiding excess with fewest sites would use $d+1$ independent sites from this list. Physical deletion can only shrink the family of safe sets.

The multiple-edge payment is optional for (2). Without it, retain all required users and isolates as in Section 2. The extra payment gives the following stronger conclusion.

In any such minimum-site excess the **same $U$** supplies distinct representatives for all $j$ sites. Use the repeated labels and one lost contact from an actual blocker for every other site. They are distinct by the payment and protection of sampled labels. In particular if $r$ labels repeat, there are $j-r$ disjoint requests on this very old part. This differs from the matching on an enlarged selection in MatchedOverlay. It does not by itself control $r$.

## 4. Cost at Ramsey order

Use the original independent uniform sample of $m$ labels from $V$ of size $N$ before cleaning as in MatchedOverlay, with template degree at most $\Delta$. Put $\rho=C/N$ and
$$
                      e_x=|E(R[N_R(x)\cap V])|.
$$
After the overlay cleaning, even allowing no neighbours anywhere, the expected union payment is at most
$$
 |R|\big(m\Delta^2\rho^3+m^2\Delta^2\rho^4\big)
          +\frac{2m^3\Delta}{N^4}\sum_x e_x^2.                     \tag{3}
$$
For two template edges at one old point count wedges and disjoint pairs separately. For the last term fix $x$ and a template edge $il$. Both ends need witnesses $h,t$ in their respective $H$ sets. All four indices are distinct since overlap edges and mixed triangles have been cleaned away. There are at most $m^2$ choices of witnesses and the two ordered label pairs must each be an oriented edge in the old link at $x$. Before cleaning this costs $(2e_x/N^2)^2$ by independence. Sum over at most $m\Delta/2$ edges. No independence after cleaning is assumed.

At the [Ramsey scale of MatchedOverlay](MatchedOverlay.md#3-scale-at-maximum-order), $m=O(C(\log C)^A)$, $N=\Omega(n)$ and $\Delta\le C^\gamma$ for fixed $0<\gamma<1/2$. The first two terms are $o(m)$ by $n=\Omega(C^2/\log C)$. The last is $o(m)$ whenever
$$
          \frac1{|R|}\sum_x e_x^2
               =o\left(\frac{C^4}{\Delta(\log C)^{2A+3}}\right).
$$
In particular a uniform bound $e_x=O(C^{2-\delta})$ suffices for $\gamma<2\delta$. These are original link counts. A thinned residual graph cannot be substituted. With this hypothesis the cleaning and payments cost $o(m)$ with high probability. The probability estimate in MatchedOverlay can be used on the surviving minimum-site witnesses with the **original** $U$ at depth exactly $j-1$, since each representative belongs to it. The blockers need not survive arbitrary extensions as exact site tests.

The general issue is to rule out (simultaneously for all chosen installations) lists violating (2), or handle links where even the optimized payment is expensive. The proof gives no universal order gain. [Checks](label_returns.py) exercise the insertion and payment arguments.
