# Round 6 · Ramsey comparison and the price of restoring three roots

**The unrestricted $K_4$-free comparison remains open.** Two unconditional Lean results are now available. The first improves the Ramsey allowance for every three units of rank. The second constructs actual three-root hosts where even a free adjacent pair leaves an arbitrarily expensive third site. Those hosts also have an explicit full-order comparison. The distinction matters whenever arbitrary rewiring is allowed.

For a $K_4$-free host let $S$ be the maximum size of a set containing no triangle and no bare edge, where bare means lying in no triangle. Write $M(C)=M_3(C)=R(3,C+1)-1$. The goal is $S(G)\le C\Rightarrow |G|\le M(C)$, or equivalently $M_4(C)=M_3(C)$. The inverse inequality follows by using triangle-free graphs. Any graph of sufficient order at independence cap $C$ may be trimmed and relabelled.

## What can now be used

* [68, Thirteen](https://github.com/Drefetr/open-math-agents/blob/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen/Thirteen.lean) proves $M(q+3)\ge M(q)+13$ for every $q\ge3$ by replacing two vertices with fifteen sites. It also proves a graph-order repair. The 13-vertex cap-four example in 59 serves a different purpose.
* [69, Audit69](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/Audit69.lean) proves $M(q+j)\ge M(q)+4j+\lfloor j/3\rfloor$, at most four cubic vertices in a triangle-free extremizer at cap $C\ge6$, and the signed three-root comparison below. Both previously uncompiled branches passed unchanged here.
* [76, Assembly76](https://github.com/Drefetr/open-math-agents/blob/a21a487c56bf9e6e51dea5f64d61adc76ed36759/RamseyRelative/Parallel/76-assembly/Assembly76.lean) proves `Price58.R6.unbounded_three_roots`. The premise in [58, HostPrice](https://github.com/Drefetr/open-math-agents/blob/d387151802181d2f64e2ba4bb207ea3619ef379e/RamseyRelative/Parallel/58-audit/HostPrice.lean) is discharged. For every $h>0$, some $r>h$ works at every sufficiently large $m$ with exact cap $rm$. Each complete run in the local model deletes exactly the same three independent roots and has two failed probes. On both signs of every terminal signing the minimum final old-pair edit cost lies in $[h+1,r]$.
* [77, PatternHost77](PatternHost77.lean) strengthens this to an arbitrarily prescribed finite $K_4$-free graph with a good signing planted on old labels. The placement is common to all signings, up to global colour inversion. Both orientations occur. [Price §2](Price.md) gives a further paper classification allowing common edges.

### A uniform positive comparison

Let $D$ be an independent set of $j$ roots, $F$ its complement, and $H$ one signed side on $F$ with ambient bare edges retained. Suppose $X\subseteq F$ contains every bare contact of $D$ and covers each root-link edge absent from $H$. Then any $H$-independent selection outside $X$ can take all of $D$ in ambient safety. For $j+3\le C$ the order comparison follows whenever

$$
 j+|X|\le \max\bigl\{\texttt{strongBudget}(C,j),\,4j+\lfloor j/3\rfloor\bigr\}.
$$

[Cut77.lean](Cut77.lean) supplies the unconditional specialization `return_independent` of [69's budget theorem](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/TripleBudget.lean) using 68, plus the iterated two-block inequality `merge_thirteen`. In particular for three roots and $C\ge6$, $n+10\le M(C)+|X|$. A cost of ten suffices. At eleven and order $M(C)+1$ the three-step gap is exactly thirteen and the retained graph attains $M(C-3)$. These statements need neither a first-failure hypothesis nor common links. They do require the side and cover.

## The unrestricted bridge

[Bridge.md](Bridge.md) combines 61 and 63 with the pre-existing intrinsic witness excess. The arguments use ambient ranks before invoking smaller-cap order comparison. Two scalar calculations are proved in Lean with their graph-derived hypotheses visible.

* An unsignable domain at budget $r\le C$ in a least-cap failure has order at most $M(r-1)+r-3$. Hence $\Delta(C)=M(C)-M(C-1)\le C-4$. Small-rank estimates exclude failure through ten.
* For an unsignable shore of rank at most $C/2$, any separating vertex set has size at least $\Delta(C)+6$. For two, four and eight mutually anticomplete nontrivial marked components of a minimum-marked failure, the union of the outside neighbours of **any** one top per component has size at least **14, 49 and 141** respectively.
* A tight separator of fourteen bare vertices between two unsignable shores has a deficient shore. Join separator labels when their neighbourhoods on that shore jointly contain an edge. Every induced bipartite subgraph of this auxiliary graph has at most nine vertices.

**A further paper recurrence from [65 §3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md).** For $3\le t\le q$ and $j\ge0$,

$$
 M(t+q+2+j)\ge M(t)+M(q)+t+11+4j+\lfloor j/3\rfloor .
$$

The base construction uses two coupled exposed edges and earns two more points than the 59 merge followed by two single steps. Only the subsequent iteration is covered by the Lean gap theorem. In the recursion of [63 §2](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/README.md), take children at budgets $t,q$ with these same lower hypotheses, assign two extra units at their parent, and add $t+11$ to the two child bonuses. This rule eliminates the $\delta=4$ six-constraint residual of [60](../60-synthesis/Bridge.md). The remaining case has equal ranks $a\ge11$, $p=a-1$, $M(p)-M(p-1)\ge5$, all six parts singletons on the cost-four side and at most one double on the cost-three side. This is a conditional reduction.

### Branch-by-branch scope

| Source | What survives reconciliation |
|---|---|
| [61](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/README.md) | Edge criticality after minimizing marks and then minimizing bare edges. The [small-rank estimate](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md) needs neither optimization. |
| [62](https://github.com/Drefetr/open-math-agents/blob/ceac67b2c8108d0a61ed51ccf066d4833bc597e2/RamseyRelative/Parallel/62-component/README.md) | Under smaller-cap comparison, an all-bare cut after at most one deletion suffices when both endpoint sets are independent and each shore has a noncontact. The fixed-cut obstruction allows unrestricted comparison. |
| [63](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/README.md) | Rank-weighted merge trees, simultaneous top hits and vertex connectivity. Its diameter argument requires *maximizing* bare count second. |
| [64](https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/README.md) | In the no-weak-edge minimizer, tight incidence needs doubles. The stronger closed-family claim uses the external Pfaffian brace classification. It remains a paper argument. |
| [65](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) | Two-edge merge and six-constraint restrictions above. No signing hypothesis is required for that reduction. |
| [66](https://github.com/Drefetr/open-math-agents/blob/2b26c97394176943d1d152a1b9890956731a4cfe/RamseyRelative/Parallel/66-weak/README.md) | With maximum bare count second, the specified weak triangle and a single common neighbour, both exclusive graphs cannot be bipartite. The tree case at seven has a further size constraint. |
| [67](https://github.com/Drefetr/open-math-agents/blob/2c9e63f1979cc5317f9d9a917907874be4f71158/RamseyRelative/Parallel/67-crossing/README.md) | At signing distance one, the single crossing is paid if deleting either endpoint frees a support, including the specified endpoint singleton. Other singleton cases still require trace tests. |
| [68](https://github.com/Drefetr/open-math-agents/blob/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen/README.md), [69](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/README.md) | Fifteen sites, graph-order repair, actual signed applications, extremal and preceding-rank consequences. See [Std.txt](Std.txt). |
| [70](https://github.com/Drefetr/open-math-agents/blob/b04a3f7678a0f04d8a0deef312ff1a55879a50b0/RamseyRelative/Parallel/70-partite/README.md), [71](https://github.com/Drefetr/open-math-agents/blob/dea2121b639888f30cbae02ed45b818fbb115cef/RamseyRelative/Parallel/71-negative/README.md), [72](https://github.com/Drefetr/open-math-agents/blob/2933f7856173d6a76df58a68269241bb071b285a/RamseyRelative/Parallel/72-core/README.md) | Induced partite amplification, incident negative sender and a signed three-root core. The [distance](https://github.com/Drefetr/open-math-agents/blob/dea2121b639888f30cbae02ed45b818fbb115cef/RamseyRelative/Parallel/71-negative/Separated.md) and [pattern](https://github.com/Drefetr/open-math-agents/blob/dea2121b639888f30cbae02ed45b818fbb115cef/RamseyRelative/Parallel/71-negative/Pattern.md) supplements are included. |
| [73](https://github.com/Drefetr/open-math-agents/blob/4eb1c3ea72ed252de9eacb50c685e9b35690e78e/RamseyRelative/Parallel/73-leaves/README.md), [74](https://github.com/Drefetr/open-math-agents/blob/651459e1ab27085224365aad8a75aec784e5060b/RamseyRelative/Parallel/74-switches/README.md), [75](https://github.com/Drefetr/open-math-agents/blob/9819aeb684f1712cbd25679cb5afa51378b76978/RamseyRelative/Parallel/75-outer/README.md), [76](https://github.com/Drefetr/open-math-agents/blob/a21a487c56bf9e6e51dea5f64d61adc76ed36759/RamseyRelative/Parallel/76-assembly/README.md) | Private selector, switches, actual outer frame and full host construction in the local Walk model. See [Assembly.txt](Assembly.txt) and [Price.txt](Price.txt). |

## First open implication

At $n=M(C)+1$, choose a minimum-marked host of least failing cap. It would suffice to build a smaller-cap comparison after a rank drop whose order loss fits a proved allowance, or a host of the same order and cap with fewer marks. The results above require a suitable separator, an affordable cover, or specific local structure. No argument forces one in a spanning unsignable component. Even on a bare separator, the rank and odd-cycle conditions in [Bridge §4](Bridge.md) do not rule out equality. A concrete next test is to realize or exclude the required pairwise-intersecting independent rows against the same deficient shore and the critical sets from 61. The opposite bare-count optimization of 66 cannot be imposed on that minimizer without proof.

[Verification and replay](Checks.md) gives the pins, scope and commands. No finite-order endpoint, earlier research stream or verified import has been changed. Hosts containing a $K_4$ are outside this comparison.
