# Five-spoke grade-eleven replay

These checks treat order 67 with fourteen high vertices, ordinary independence twelve or thirteen, maximum bare degree eleven, and a marked $p=(11,5)$. The written proof supplies the terminal reductions and the exclusion of grade-eleven vertices with fewer than five low bare neighbors.

Run from the repository root with Node.js. The replay uses the Node.js standard library and was tested with Node.js 22.17.0.

```text
node order67_five_spoke_replay/replay.js
```

Pass `old-y`, `old-x`, or `old-c` as the first argument to run one scope. The driver asserts the exact cuts, graph completions, optimistic passes, complete labels and incidence bounds. It writes the census to standard output.

| Scope | Necessary-condition replay |
| --- | --- |
| `old-y` | Excludes an old $Y=(11,7)$ with 18,146 bare graph completions and minimum weighted low incidence 335. |
| `old-x` | Excludes an old $X=(10,8)$ across its eight possible chosen-$W$ profiles, using the old-$Y$ exclusion. The smallest weighted low incidence is 267. |
| `old-c` | In the branch where $X,Y$ are absent globally, excludes an old $C=(11,6)$ across 1,903 completions with zero optimistic survivors. |

The shared checker enumerates bare-independent high supports, applies the local terminal bounds and tests all compatible high labels. The old-$X$ and old-$C$ checks share the crossing-matrix enumeration with their respective budgets. The analytic argument reduces each scope to the profiles listed in its source.
