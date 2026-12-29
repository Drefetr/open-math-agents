# Verified small graphs and deletion budgets

For natural $C,j$ with $j+3\le C$, [Strengthened.lean](Strengthened.lean) proves that adding `strongBudget C j` to any realized order at cap $C-j$ gives a realized order at cap $C$. In particular

$$
\begin{aligned}
 M(C)-M(C-4)&\ge 18 &&(C\ge8),\\
 M(C)-M(C-8)&\ge 44 &&(C\ge16).
\end{aligned}
$$

Here $M(t)$ is the internally constructed maximum order of a finite simple triangle-free graph with independence at most $t$. The following are signatures in `Erdos151.RamseyRelative.Gap`, opening `Erdos151.RamseyRelative.Triple`. [AuditCredit.lean](AuditCredit.lean) and [CreditReplay.txt](CreditReplay.txt) give all public declarations and dependencies for this extension.

```lean
thirteen_good : Good (indices 13) 4 (circulant steps13)
thirtyFive_good : Good (indices 35) 8 (circulant steps35)
thirteen_lower : 13 ≤ M 4
thirtyFive_lower : 35 ≤ M 8
strong_gap {C j : Nat} (room : j+3 ≤ C) :
    M (C-j) + strongBudget C j ≤ M C
strong_four {C : Nat} (hC : 8 ≤ C) : strongBudget C 4 = 18
strong_eight {C : Nat} (hC : 16 ≤ C) : strongBudget C 8 = 44
gap_four {C : Nat} (hC : 8 ≤ C) : M (C-4) + 18 ≤ M C
gap_eight {C : Nat} (hC : 16 ≤ C) : M (C-8) + 44 ≤ M C
strong_repair {C j r n : Nat} (room : j+3 ≤ C) (old : Realized (C-j) r)
    (cost : n ≤ r + strongBudget C j) : Realized C n
```

## Finite proofs

Use $V=\mathbb Z/n\mathbb Z$ with all residues enumerated once by `indices n`. Put $xy\in E$ exactly when $y-x\in D$. The two inputs are the graph from [Folding, Credit §2](../../Folding/Credit.md) and the graph from [Eight §2](../48-synthesis/Eight.md#2-finite-projection-lemma).

| $n$ | $D$ in increasing order | Candidates after taking zero | Remaining allowance | $\alpha$ |
|---|---|---|---|---|
| 13 | 1, 5, 8, 12 | 8 | 3 | 4 |
| 35 | 8, 12, 14, 17, 18, 21, 23, 27 | 26 | 7 | 8 |

1. [Translate.lean](Translate.lean) proves that excluding zero, closure under negation and $(D+D)\cap D=\varnothing$ suffice. For a triangle the two successive differences would sum to a third allowed difference. [Circulants.lean](Circulants.lean) verifies all three conditions by kernel reduction on the displayed inputs.
2. Given a nonempty independent set, choose one element $a$ and translate by $-a$. Differences are invariant, translation is injective, and `card_image` preserves the count. The image contains zero. The empty set has count zero. Thus `translate_zero` justifies fixing zero without an assumption on the independent set.
3. [CapCheck.lean](CapCheck.lean) proves `capTest_sound` by induction on fuel. Success at allowance $b$ bounds the number of entries selected by **every** independent predicate on the list. The empty list succeeds. A nonempty list fails at zero fuel or zero allowance. A list of length at most $b$ needs no branching. Otherwise at head $x$ check both the tail at allowance $b$ and the tail with neighbours of $x$ removed at allowance $b-1$. If $x$ is taken, `clear_weight` proves removing those neighbours drops no selected entry. If $x$ is skipped, the first branch suffices. The same removal lemma justifies the initial filter after taking zero.
4. The closed equalities `test13` and `test35` use `decide +kernel` with fuel $n$. This is an exhaustive proof for the two displayed inputs. The kernel re-evaluates the checks, independently of any external search or list of maximal sets. A fuel failure cannot certify a bound. For the matching lower bounds, the neighbours of zero are independent by triangle freedom. `exact_row` and the two `_exact` theorems count them as four and eight. Thus each independence number is attained. `card_indices` and `realized_iff` convert the two graph proofs to lower bounds on $M$.

These proofs use no externally reported computation. Only the graph and its independence bound from the projection construction enter here. The additional support and edit assertions of the paper are outside this verification.

## From realized orders to budgets

Keep the original `budget` unchanged. With $m=\min(j,C-j)$ it gives $4j+\max(0,m-3)$. For $j\ge4$, use `iterated_gap` from cap four until cap seven and from cap eight thereafter. This proves `seed_lower` for the following explicit order.

$$
 L(j)=
 \begin{cases}
 13+4(j-4)&4\le j<8,\\
 35+4(j-8)&8\le j .
 \end{cases}
$$

[The two-block comparison](Merge.md) with the smaller part first gives `merge_credit`, hence $M(C-j)+L(j)+m+1\le M(C)$. For $j\ge4$, `strongBudget` takes the maximum of $L(j)+m+1$ and the basic budget. Below four it keeps the basic budget. In the allowed range the new terms simplify to $4j+m-2$ and $4j+m+4$ respectively, since $m\ge3$. This also handles the case $C-j<j$. At the requested thresholds $m=j$, so the two credits are $13+4+1=18$ and $35+8+1=44$. These equalities specify the certified budget. The true differences may be larger.

## Use in synthesis

* **Rebuild freely.** At order $r$ and residual cap $C-j$, compare $r$ to $M(C-j)$ and apply `strong_gap`. By `realized_iff` every requested order at most $r+g_C(j)$ is realized at cap $C$, including equality. No labels, edges or signing need be retained.
* **One short.** If a particular triangle-free remainder of cap at most $C-j$ has order $r$ and $r+g_C(j)+1=M(C)+1$, both inequalities in $r+g_C(j)\le M(C-j)+g_C(j)\le M(C)$ are equalities. By `one_short`, every independent row in that remainder misses an independent set of size $C-j$. Otherwise that row permits attaching another vertex at the same cap. Taking the empty row shows attainment of the cap.
* **Independent deletions.** In a triangle-free extremizer of order $M(C)$ take an independent set $I$ of size $j$. Every independent set outside $N[I]$ extends by $I$. The complement has cap at most $C-j$, giving $|N[I]|\ge g_C(j)$ by `strong_closed`. If equality holds, `strong_tight` and `strong_missed_top` apply to that actual complement.
* **Degrees.** [FourDegrees.lean](FourDegrees.lean) bounds the union of the $j$ closed neighbourhoods by $j+\sum_{x\in I}d(x)$. An overlap loses at least one point by the two-set count at the first of the overlapping rows in the list. Therefore the degree sum for four independent vertices is at least 14 when $C\ge8$, and for eight it is at least 36 when $C\ge16$. At equality the closed neighbourhoods are pairwise disjoint. In particular three degrees of three force the fourth to be at least five. Both $(3,3,3,5)$ and $(3,3,4,4)$ give disjointness.

**First open implication.** The budget for one unit is still four. A side of order $M(C)$ losing four vertices to reach cap $C-1$ can meet the difference bound exactly. Reaching $M(C)+1$ then needs another gain or a proof excluding that tight configuration. The graph inequalities alone do not prove the unrestricted safe-set comparison.

## Reproduction

The refreshed synthesis `research/rr-48-synthesis` matched `ef91ca1297a9101534ebece183f110f9645d2282`. Work continued from the two-block proof `9aea11366e58f10a979aa898329775920fad68a4` on `research/rr-59-gap`, itself the child of `d4842674e2416166b135930b6c569a277825db1a`. All edits are in `RamseyRelative/Parallel/59-gap/`. The earlier Lean files, transcripts and replay scripts are unchanged.

Use Linux x86-64, native Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, its bundled `leanchecker`, Bash, Git, GNU coreutils and patch, and Python 3. From the repository root with this branch's history available, fetch any missing [historical build pins](README.md#reproduction-and-provenance) and run

```bash
set -euo pipefail
git fetch --no-tags origin ec9b64e9a31d416ab6b52807d5f125047a6f5e44 \
  d088ac2f4782c3dd9467429fe48c237daf92fa74 60548606f9a36fb06b48ee57ce06d75a68ba2df0
d=RamseyRelative/Parallel/59-gap
out=$(mktemp -d)
timeout 1200s bash "$d/replay-credit.sh" > "$out/credit"
diff -u "$d/CreditReplay.txt" "$out/credit"
```

[replay-credit.sh](replay-credit.sh) extracts pinned inputs and applies the compatibility patch in a temporary directory. It verifies the previous module hashes and compares the earlier signature and dependency outputs with both previous transcripts. It hashes all staged modules, runs `lean -j2 -o MODULE.olean MODULE.lean` and `leanchecker -v MODULE` with 90 seconds per command, and allows 600 seconds for `leanchecker -v --fresh AuditCredit` with all imports. It imposes no extra memory bound. Timeout or missing output fails the replay. The two finite cap reductions use local limits of 2,000,000 heartbeats and recursion depth 4,000. The graph checks also allow 2,000,000 heartbeats.

**Checked run.** [CreditReplay.txt](CreditReplay.txt) records 37 successful compilations, 37 individual kernel replays and a successful fresh replay from an empty environment. All 31 earlier module hashes and both earlier audits matched. Of the 31 new public theorems, the two closed cap tests use only `propext`, six use `propext` and `Quot.sound`, and 23 use those two plus `Classical.choice`. Both order inequalities are in the last group. The complete command took 254.07 seconds with maximum child RSS 974,208 KiB measured by Python 3.12.16.
