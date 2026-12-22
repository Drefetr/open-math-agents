# The colourable case with 29 high vertices

The thirteen certificates in §4 exclude this case in the common completed-graph model of Order67Lower.py. They use the comparison floors established in Order67LowerOverlap.md. The two new pure-degree-twelve deductions in §2 work at any high count.

## 1. Counting deletable edges

Fix a good two-colouring of the marked edges. Every ambient triangle has exactly one edge of its minority colour. Write \(N\) for the number of marked edges that are **never** minority, \(M\) for the number of marked edges and \(T\) for the number of ambient triangles. The inequality \(N\ge M-T\) allows an edge to be minority in several triangles.

For a vertex \(v\), let \(h_v=d_v-b_v\) and let \(U_v\) count ordered nonedges in its completed marked link, excluding loops. The actual link is a subgraph of this completed link. Hence
\[
  6(M-T)\ \ge\ \sum_v\big[h_v(4-h_v)+U_v\big].
\]
When \(N\le r\), the right side is at most \(6r\). This gives the row named **tri**.

When \(N=0\), select one triangle witnessing each marked edge as minority. All selected triangles are distinct since a triangle has a unique minority edge. For each vertex \(v\), its \(h_v\) incident marked edges therefore require at least \(h_v\) distinct triangles through \(v\), even if several of those edges occur together in one triangle. Equivalently, the link at \(v\) must have at least \(h_v\) edges. This excludes \(h_v=2,3\) by triangle-freeness of the link. It also excludes \(h_v=4\) when the completed link has independence number \(k=3\), as three independent vertices leave at most three edges. These exclusions give **miss**. They rely on \(N=0\), a stronger condition than \(M\le T\).

Make a conflict graph on the \(N\) never-minority edges by joining two if some ambient triangle contains both. A triangle of conflicts would consist of three pairwise incident edges. If they form an ambient triangle, one is minority. If they have a common endpoint, the three opposite endpoints must be pairwise adjacent, giving an ambient \(K_4\). Both are impossible. A triangle-free graph on at least \(\binom{j+1}{2}\) vertices contains an independent \(j\)-set. Indeed, a degree at least \(j\) gives one directly, and otherwise removing a closed neighbourhood leaves at least \(\binom{j}{2}\) vertices for induction.

Delete an independent family of \(j\) conflict vertices from the coloured edges. Each triangle retains its minority edge and at least one majority edge. Thus, for either colour, the graph consisting of all bare edges and the surviving edges of that colour is triangle-free. An independent set in it contains neither an ambient triangle nor a bare edge, so has size at most thirteen.

Let \(p_v,q_v\) be the resulting comparison degrees and \(w_v=d_v+b_v\). Then \(b_v\le p_v,q_v\le d_v\), \(p_v+q_v\le w_v\) and \(\sum_v(w_v-p_v-q_v)=2j\). When \(h_v>0\), a triangle through \(v\) loses at most one edge, so \(p_v+q_v>2b_v\). With the floors of Order67LowerOverlap.md, put
\[
  f(i)=2(i^2+T_{12}(66-i))-67i,\qquad
  s(d,b)=-\min_{p,q}\{ f(p)+f(q)-53(d+b-p-q)\},
\]
where the minimum uses these local restrictions. The summed neighbourhood inequality in Order67LowerFloors.md gives
\(\sum_v f(p_v)\le0\) and \(\sum_v f(q_v)\le0\). Consequently \(\sum_v s(d_v,b_v)\ge106j\). This is the target contradicted by the prices.

## 2. Two pure-degree-twelve inequalities

Let \(x\) have \(b_x=d_x=12\). Write \(S=N_G(x)\), an independent set of twelve anchors, and consider the 54 vertices outside \(S\cup\{x\}\). Let \(Z\) be the outsiders with no bare contact into \(S\) and put \(z=|Z|\). Let \(P_y\) consist of outsiders whose unique bare contact is \(y\in S\). Each \(|P_y|\le2\), since \((S\setminus\{y\})\cup P_y\) is safe. Write
\[
 D=\sum_{y\in S}(2-|P_y|),\quad
 \ell_y=b_y-t_y,\quad
 D_0=\sum_{y\in S}(2-\ell_y)_+ .
\]
Here \(t_y\) counts high bare neighbours of \(y\). An anchor is full if \(|P_y|=2\), so there are at least \(12-D\) full anchors.

Use the established pure-root bounds **card_Z_twelve**, **twelve_positive**, **twelve_defect**, **twelve_three** and **twelve_clipped** from the supplied proof. Their hypotheses include the common spare condition. In the present notation these bounds give
\[
 z\le3,\qquad D\ge1\ (z>0),\qquad D\ge2z-2,\qquad
 D\ge6\ (z=3),\qquad C\ge166.
\]
The quantity \(C\) is the sum of capped doubled contact charges plus the high-outsider slack \(\sigma\). At a pure root every outsider with zero, one or at least two bare contacts contributes respectively \(0,2,4\) before adding the slack. Each high outsider receives four after adding the slack. In particular
\[
 C=168+2D-4z+\sigma,\qquad
 \sigma=4|Z\cap H|+2\sum_{y\in S}|P_y\cap H|,
 \qquad
 C\le4(|H|-1-t_x)+2\sum_{y\in S}\ell_y.
\]
Here \(H\) denotes the high set. Since the number of low elements of \(P_y\) is at most \(\ell_y\), we have \(D_0\le D+\sum_y |P_y\cap H|\le D+\sigma/2\).

**First inequality.** For every such root,
\[
                       3C\ge492+2D_0.
\]
If \(z\le2\), use \(C\ge166\) twice and \(C\ge160+2D_0\) once. If \(z=3\), use \(C\ge168\) twice and \(C\ge156+2D_0\) once. Substitution of the displayed upper bound on \(C\) gives the additional **priv** row of rate \((3,2)\).

**Second inequality.** Either every pure degree-twelve root has \(C\ge168\), or
\[
                       \sum_{v\notin H}\min\{2,(3-t_v)_+\}\ge2.
\]
To prove this, fix a root with \(C<168\). By evenness, \(C=166\). The formula for \(C\) forces \(z=1\) or \(2\). At \(z=1\) we have \(D=1,\sigma=0\). At \(z=2\) we have \(2\le D\le3\) and \(\sigma=2(3-D)\). In either case all members of \(Z\) are low, and there are \(\sigma/2\) high private outsiders.

For every \(u\in Z\), each full anchor \(y\) requires a neighbour of \(u\) in \(P_y\) by **protect**. Indeed, adjoining \(u\) to the safe thirteen-set \((S\setminus\{y\})\cup P_y\) must create a bare edge or triangle. The obstruction must involve a member of \(P_y\). The selected neighbours are distinct since the \(P_y\) are disjoint. At least \(12-D-\sigma/2\) of them are low. Also \(u\) has a neighbour in \(S\) by **A_nonempty**. Its edge is marked by definition of \(Z\). If \(z=2\), the other member of \(Z\) is adjacent to \(u\), since otherwise adjoining both to \(S\) gives a safe fourteen-set. This neighbour is low too. All these neighbours are distinct and none of the counted low neighbours or marked anchor edges contributes to \(t_u\). The degree bound therefore yields
\[
   t_u\le13-\big((12-D-\sigma/2)+1+(z-1)\big)
       =\begin{cases}1&z=1,\\2&z=2.\end{cases}
\]
Thus the members of \(Z\) alone supply at least two units of the claimed sum.

The [Lean count deductions](../Order67G11LowerTwelve.lean) prove both inequalities from the indicated guard and contact counts.

## 3. Coverage and replay

The rows in the next table partition the possible values of \(N\). The upper endpoint is the value \(r\) used in **tri**, omitted in the last row. For \(j=0,1,2\), the **full** branch requires \(C\ge168\) at every pure twelve. The other two branches impose the second alternative from §2 as **rare**. They separate zero low vertices of ordinary degree at most ten (**long**) from at least one (**short**). These three branches cover all graphs, with overlap allowed. For \(j\ge3\) the first inequality of §2 suffices without this split.

| \(N\) | \(j\) | Cases |
|---|---:|---|
| 0 | 0 | full, long, short |
| 1–2 | 1 | full, long, short |
| 3–5 | 2 | full, long, short |
| 6–9 | 3 | all |
| 10–14 | 4 | all |
| 15–20 | 5 | all |
| 21 or more | 6 | all |

## 4. Integer results

Run `python3 -B Order67Colour29.py` beside Order67Lower.py. The script imports the common system and checks the comparison table against scalar propagation from the overlap inputs. Run `python3 -B Order67LowerOverlap.py` separately to verify those inputs. Only `--fit` uses a numerical solver. The replay checks all 15,591 columns of every case with integer arithmetic, including the common correction for rounding. The following numbers are the verified upper bounds for \(\sum_v s(d_v,b_v)-106j\), multiplied by \(10^8\).

| \(j\) | full | long | short | all |
|---:|---:|---:|---:|---:|
| 0 | −24476891714 | −738219481 | −1027675240 | |
| 1 | −24850491444 | −1379294404 | −184429249 | |
| 2 | −28803146624 | −4402046380 | −5043295290 | |
| 3 | | | | −1608434284 |
| 4 | | | | −2787314660 |
| 5 | | | | −4894808555 |
| 6 | | | | −14372712381 |

All are strictly negative. This is a computer-assisted exclusion using the common graph reductions, published triangle-free inputs and independently replayable integer prices.
