# Restoring different roots for different safe selections

This research starts at [checkpoint 111](../Parallel/111-synthesis/README.md), commit [59ed764](https://github.com/Drefetr/open-math-agents/commit/59ed764c1523e9e9c515f25aff42139b4d8ed626). The all-cap comparison remains open. The new construction replaces deleted vertices by sites with freely chosen contact sets. Which original vertices pay for a selection depends on which sites it uses.

**The bare crossing on the ten.** [Guard](Guard.md) allows any safe quartet of deleted labels to pay for the four exceptional site selections. It gives a uniform repair when three independent classes cover the hub contacts subject to two anticompleteness tests. Separately, at cap $C-3$, both extra roots must have alternating paths of length 3, 5 or 7 with every second edge supported inside the same exterior. [GuardFamily](GuardFamily.md) gives genuine hosts where both paths share their witness, the two opposite profiles fail and **every** single independent auxiliary guard misses a maximum selection. Two adjacent exterior labels assigned to different sites repair all these examples. The existence of a quartet or another affordable return in every first failure is open.

**Mixed losses 9, 9, 10.** [MixedRows](MixedRows.md) forces a single alternating six-cycle and a combined cost of 19 or 20. [Twenty](Twenty.md) recovers the full cost when the two guard assignments pass on the enlarged exterior. With five tips on the ten, the only remaining possibility has an extra bare contact witnessing the opposite crossing, with all three crossings of loss at least eleven. With four tips, additional link obstructions are forced on that same exterior. [Bare](Bare.md) couples the tight selections of the exceptional case. An infinite family in [Twenty §5](Twenty.md) shows that three choices of contacts really can raise the safe cap by one. A single new exterior contact class repairs that family. The unrestricted comparison and the full mixed-price case remain open.

**The nineteenth vertex.** [Private §§1–4](Private.md) resolves the alternating six-cycle left by [8ba3af7](https://github.com/Drefetr/open-math-agents/commit/8ba3af70a27c3fc2ac9289641b7b3e83a4b6899a). Keep four of the deleted triangle witnesses and replace the other fifteen labels. The resulting graph has the original order, remains $K_4$-free, respects the same safe-set cap and has fewer marked edges. This excludes three disjoint edges of ambient loss nine in any one link of a minimum-marked first failure. [Cycle.lean](Cycle.lean) proves the repair under explicit row hypotheses. Deriving those hypotheses from the losses remains a paper argument.

In a finite simple $K_4$-free graph an edge is marked if it lies in a triangle and bare otherwise. A safe set contains neither a triangle nor a bare edge. Write $S(G)$ for maximum safe size, $M(C)=R(3,C+1)-1$ with $M(0)=0$, and $\Delta_j(C)=M(C)-M(C-j)$. The objective is $|G|\le M(C)$ whenever $S(G)\le C$. It permits arbitrary rewiring since a triangle-free extremizer can be restricted to the required order.

## The recurrence

Choose any safe set of $j$ roots. Delete $L$ labels including them and retain the actual exterior $R$. For each root specify a set of exterior contacts. Require that deleting the roots whose contacts are met removes every bare or triangular conflict with an intrinsic safe selection of $R$. The three local tests in [Reopening §1](Reopening.md) suffice. In particular a triangle involving one root needs attention only when the other two labels still have a common neighbour in $R$.

Add a triangle-free graph on $f$ new sites. Give each site an independent row in $R$, with disjoint rows for adjacent sites. For every independent selection $B$ of sites, let $r(B)$ count roots whose entire contact set is covered by the union of their rows. For integers $d,h\ge0$, require
$$
 r(B)+h\ge |B|+d.
$$
The new graph $G'$ then satisfies
$$
 |G'|=|G|-L+f,\qquad S(G')+d\le S(G)+h.
$$
No new triangle is created. Hence the old part of any safe selection is intrinsically safe on $R$, and it can take all $r(B)$ roots in the original host. New edges are bare. In particular the number of marks strictly decreases if any deleted vertex met a mark.

**Paying for a sequence.** Repeat on the actual output, recomputing all witnesses. Write $D=\sum_i(d_i-h_i)$ and $P=\sum_i(L_i-f_i)$. The final order is $n-P$ and the cap is at most $C-D$. If $0<D\le C$ and comparison holds at $C-D$, then
$$
 n\le M(C-D)+P .
$$
Thus $P\le\Delta_D(C)$ pays for the entire sequence. The same implication holds from a signable final graph, by taking one signing side, even without smaller-cap induction. At $D=0$ and $P\le0$, a strict mark drop anywhere contradicts minimum marks at the initial order by restriction. Intermediate graphs need no minimality or signing assumption. These statements allow an intermediate increase of the cap. They require the original graphs at each step, since a numerical order comparison by itself supplies no contact sets for the next step.

## Consequences

1. [Surrogates](Surrogates.md) applies the rule to $t$ disjoint pairs that individually return to every ambient-safe set outside their rows. Their endpoints must be safe together. Form the graph of crossing edges with surviving tips after deleting the row union. A cover by $b$ endpoints allows $b$ isolated sites regardless of the number of tips. At a least failing cap the union must therefore cost at least $1+b+\Delta_{2t-b}(C)$. The argument charges the same cover across the whole selection.
2. [Surrogates §3](Surrogates.md) and [Reopening §2](Reopening.md) give the row intersections and exclusive costs for three disjoint pairs of ambient loss nine in a common neighbourhood. [Private](Private.md) proves that even a triangle witness shared by the reopened pair and the opposite crossing can be handled. Thus the matching number of the loss-nine edges in each link is at most **two**. When 103 supplies a three-edge matching in a link, at least one of its prices is at least ten.
3. [Reopening §4](Reopening.md) permits new bare edges in the exterior itself. The square example shows an unbounded saving over returning one fixed triple of prescribed roots.
4. [Minority](Minority.md) strengthens the signed obstruction at two successive four-point gains. It excludes a loss of nine through **cap fourteen** for ambient returns and for the full-hit deletions of [111, LossNine](../Parallel/111-synthesis/LossNine.md). It leaves more general support-based deletions open. This does not establish the full comparison at thirteen or fourteen.
5. [Trace](Trace.md) treats a different possible comparison. Take blocks of ambient ranks $a\le b$, $a+b=C+1$, with $a\ge2$ and $s\le a-2$ leftover labels. Set $t=a-s$. Under smaller-cap comparison, if at most $\max(t+4,2t+1+[a<b])$ listed crossing constraints meet every pair of tops by containment, comparison follows. A remaining seven-constraint failure would have $a\ge13$ and require an unsignable graph of order $M(a)$ at cap $a$.

The missing general statement is an existence theorem for an affordable sequence, a strict descent, or a suitable decomposition in **every** first failure. None follows just from the existence of the local rows. The finite-order safe-22 endpoint and graphs containing $K_4$ are separate questions.

## Verification

[JointRepair.lean](JointRepair.lean) proves the graph transfer using the [78 definitions](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Return.lean). The namespace is `Erdos151.JointRepair`. The main declarations are `no_site_triangle`, `no_four`, `project`, `restore` and `cap`. The cap is stated on a pair of lists of distinct old and new labels. The profile hypothesis supplies a list of restorable roots for each site list. The sequence argument, Ramsey comparisons and structural reductions are paper deductions.

The six-cycle proof in `Erdos151.SixCycle` uses [Fifteen.lean](Fifteen.lean) for the concrete graph and profile, [SixRoots.lean](SixRoots.lean) for restoration and [Cycle.lean](Cycle.lean) for `recover_nineteen`. See [Private §5](Private.md) for its exact inputs and proof boundary.

[SplitSites.lean](SplitSites.lean) checks the modified graph and group bounds. [Twenty.lean](Twenty.lean) proves `Erdos151.Mixed.recover_twenty` from two local guard assignments, giving the order, clique exclusion, cap and strict mark decrease. The application to the original price rows is on paper. [bare.py](bare.py) replays both profiles and [mixed.py](mixed.py) checks the split case and the input and output caps for the family in §5.

[Guard.lean](Guard.lean) proves `Erdos151.Mixed.Guard.recover_guarded` with explicit ordinary and quartet coverage tests. [guard.py](guard.py) computes the caps of both example families. [paths.py](paths.py) checks the supported path criterion against all contact rows on small bipartite links. The path theorem and the infinite constructions are paper proofs.

With Lean 4.33.1, Python 3.10 or later and standard shell tools, run from the repository root

~~~bash
bash RamseyRelative/JointRepair/replay.sh
~~~

The script accepts a local copy of 78's `Return.lean` as its optional argument. Otherwise it uses the pinned Git object locally or retrieves the pinned raw file. It verifies the SHA-256 before compilation and uses a temporary build directory. [Checks.txt](Checks.txt) records the fresh kernel replay and controls. The reported dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

[check.py](check.py) tests the 18 sites, the six-root crossing shapes, all three ways of reopening one exclusive label in a nine-vertex local model, the square family and the trace constructions. The local model has a hub, a rooted four-vertex path with optional closing edge, one reopened label and three exterior labels including a specified tip. It tests the row obligations independently of minimality or the numerical price. [minority.py](minority.py) checks short links, support sizes, edge floors and the cap-twelve arithmetic used at fourteen. [private.py](private.py) checks the fifteen sites by two independent counts. [witnesses.py](witnesses.py) tests all three rotations on the same graph with overlapping witnesses. All controls are reproducible with the Python standard library. No verified endpoint or earlier certificate is changed.
