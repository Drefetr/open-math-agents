# Projection certificates and failures

The verifier implements the original one-layer-per-index tests at **any** $0\le h<r$. Budget zero is included as a diagnostic. Use [Transfer §5](Transfer.md) at positive budgets. Its proof needs (i), (ii) and the positive relaxed margin. The [unbounded theorem](README.md) uses a different sufficient condition proved directly.

## 1. Results

| Input | $h$ | $\#\mathcal A,\#\mathcal B,\#\mathcal P$ | Eligible | Compatible pairs | $D$ with excessive loss | $\min(c-\#L)$ | Relaxed margin | First failure |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| [35](35.json) | 7 | 2592, 768, 750 | 4568 | 176525 | 9396 | 0 | 1 | none |
| [Relabelled 35](permuted.json) | 7 | 2592, 768, 750 | 4568 | 176525 | 9396 | 0 | 1 | none |
| [Cheaper 35](cheap.json) | 4 | 2592, 768, 750 | 335 | 3602 | 0 | 0 | 4 | none |
| [13](13.json) | 3 | 27, 12, 12 | 79 | 407 | 4 | 0 | 1 | none |
| [Andrásfai 26](andrasfai0.json) | 0 | 17, 9, 2 | 128 | 8256 | 1 | −7 | 2 | (iii) |
| [Andrásfai 26](andrasfai1.json) | 1 | 17, 9, 2 | 1600 | 298365 | 27 | −7 | 1 | (i) |
| [Andrásfai 26](andrasfai2.json) | 2 | 17, 9, 2 | 6580 | 2633700 | 352 | −8 | −1 | (i) |
| [Complete bipartite 3+3](bipartite.json) | 1 | 1, 1, 0 | 16 | 100 | 7 | −3 | −1 | (ii) |

Here excessive means $|L(D)|>|D|$. The two minima use the **actual** $c$, with relaxed margin $\min(c+r-|L|-h)$. Thus excess alone is not a counterexample. Pairs are unordered and include repetitions. For the 35 graph the steps are $\pm8,\pm12,\pm14,\pm17$ modulo 35. The relabelling is $j\mapsto 12j+3\bmod 35$, moving the distinguished point to 3. At budget seven we checked all 10,435,596 unordered pairs and covered 8,731,848 damage sets. All 4,568 masks match [Eligible.txt](../48-synthesis/Eligible.txt) exactly as a multiset. This gives the finite input to exact price eight.

For 13 the steps are $\pm1,\pm5$. [41](https://github.com/Drefetr/open-math-agents/tree/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third) uses a special exception argument. Our literal check recovers the four triples
$$
 \{2,6,7\},\ \{3,4,9\},\ \{4,9,10\},\ \{6,7,11\}
$$
where $|L|=4>3$. The verifier has no exceptions coded into it. Here is why the two approaches agree on the outcome. In an exception $D$ lies outside $S$. When $e(X)>|x|$ the base charge is already at least four. At equality 41's finite observation gives $|x|\le1$. At least two indices of $D\setminus x$ remain, each having a neighbour in $S$ by diameter two. Thus the full charge suffices as well. Separately the direct control computes $c$ for **all** applicable pairs $(D,X)$.

## 2. Independent enumeration and exact pruning

[verify.py](verify.py) takes a UTF-8 JSON object with exactly the keys `n`, `r`, `zero`, `h`, `edges`. The labels are $0,\ldots,n-1$. The first four values are integers, $2\le r<n$, `zero` is the distinguished label, and `edges` is a list of two-element arrays of distinct labels, each undirected edge once in either orientation. No loops, repeated keys or duplicate pairs are allowed. Vertex masks use bit $i$ for label $i$. There is no fixed machine word limit. The verifier uses no search transcript, group orbit assumption or solver.

* Check regularity, no common neighbour for adjacent pairs and a common neighbour for every nonadjacent pair. Thus $S=N(\mathrm{zero})$ is independent of size $r$. Enumerate maximal cliques of size at least $r$ in the complement by pivoting. At each node the pool and processed vertices are common neighbours of the current clique. A maximal completion avoiding processed vertices must include the pivot or a nonneighbour of it, since otherwise the pivot extends it. Process those choices in order, moving each to the processed set after its branch, so the first chosen option uniquely assigns a completion. A pool too small to reach $r$ cannot contribute. At size $r$ any further common neighbour in either set proves failure. Every larger independent set would extend to a maximal one. Hence in the passing case all supports appear exactly once.
* Enumerate $x$ **outside** $S$ in increasing order while the induced cost is affordable. For this fixed $x$, every $i\in S$ with a single-layer support at $i$ avoiding $x$ is forced. Add these points and enumerate all affordable subsets of the remaining $S$ indices, checking the full $\mathcal A$ incidence bitset. The forced cost is used only at this particular $x$. Extensions of $x$ may release forced choices. Edge cost within each separate enumeration is hereditary. This partitions the full eligible domain by its outside part, including nonminimal hits. Rebuild the actual edge sets and check (i). Scan every unordered pair with replacement, charging the union of its edge sets and using bitset intersection to test a common missed $\mathcal B$ support.
* For damage put $U=D\setminus S$, $I=D\cap S$. Single-layer incidence gives $L(D)=L(U)\cup I$. For a fixed $x\subseteq U$ only the cheapest eligible $X$ with that outside part matters. Write $a_i=|N(i)\cap(U\setminus x)|$. Then
  $$
  c-|L(D)|=e(X)+|U|-|x|-|L(U)|+
       \sum_{i\in S} a_i-\sum_{i\in I}(a_i-\mathbf1_{i\in L(U)}).
  $$
  Select up to $h-|U|$ largest positive savings. This is an exact minimum, simultaneously for both tests. The last two sums combined are nonnegative, so a lower bound on $e(X)-|x|$ over **all** rows permits early skipping even if (i) fails. The minimum is initialized above zero since $X=S,D=\varnothing$ always gives at most zero.
* All $U$ up to size $h$ are enumerated. For $u=|U|,\ell=|L(U)|$ and $a,b$ points of $I$ inside and outside $L(U)$, respectively, the multiplicity is $\binom{\ell}{a}\binom{r-\ell}{b}$, with $a+b\le h-u$. Excess occurs exactly at $a<\ell-u$. The count of all damage sets must agree with $\sum_{j=0}^h\binom{n}{j}$.

The source C++ enumerates affordable masks by all increasing prefixes. The source Python branches on the first unhit support before adding spare points. They use different domain partitions from the one above. The [original transcripts](../48-synthesis/Projection.txt) and [second check](../48-synthesis/Verify35.txt) are consistent, including the distinction between **all** unordered pairs and the compatible subdomain. The independent verifier recalculates the domains before any external certificate comparison.

## 3. A uniform obstruction with first budgets

For every $r\ge3$ take the Andrásfai graph on $\mathbb Z/(3r-1)$ with differences in $[r,2r-1]$. This is a symmetric interval of length $r$, and $S=[r,2r-1]$. Neighbourhoods are independent and those of nonadjacent distinct vertices overlap. Translate a point of an independent set to zero. Lift the others to $[1-r,r-1]$. The extreme difference is at most $2r-2$, so independence forces it to be at most $r-1$. Hence the supports are exactly the cyclic intervals of $r$ consecutive labels, giving $\alpha=r$. The members of $\mathcal A$ start at $1,\ldots,2r-1$, with just the two disjoint end intervals in $\mathcal P$.

* **(i) first fails at one.** For any structural input, each point of $x$ has a neighbour in $X$ because $N(j)\in\mathcal A$ for every $j\notin S$. In particular $|x|\le 2e(X)$, so zero passes. Here $X=\{r-1,r+1,2r\}$ hits every required interval, has just the edge between its extreme labels, and $|x|=2$.
* **(ii) first fails at two.** With no paid edge both outside parts are empty. With just one in the union they are contained in its endpoints. If both endpoints lie outside $S$, a paying row hits $S$ at some $i$ adjacent to neither endpoint, and $N(i)\in\mathcal B$ misses both rows. Otherwise write the edge as $ij$ with $i\in S$. The only possible outside label is $j$. If $j$ misses some $i'\in S$ use $N(i')$. If $j$ sees all of $S$, its neighbourhood equals $S$ and the paying row can only be $\{i,j\}$. Then $i$ must see every label off $S$ to hit all their neighbourhoods, impossible since $3r-1-r>r$. At budget two take $X=Y=\{0,r,2r-1\}$. The two nonzero points hit all of $\mathcal A$ and 0 blocks all of $\mathcal B$.
* **(iii) already fails at zero**, by $X=S,D=\varnothing$ with $r-2$ lost. The **relaxed** inequality first fails at two, by equality for this same witness. For $h\le1$ every applicable $x$ has size at most one, so $e(X)\ge |x|$ by the endpoint argument and $c\ge|D|$. The two disjoint end intervals ensure $r-|L(D)|\ge2-|D|$.

The complete bipartite control has $S=\{3,4,5\}$ and the repeated row $\{0,3\}$ already violates (ii) with one edge. These are failures of sufficient tests. They do not demonstrate successful host repairs.

For the cube graph used in the theorem, the ordinary loss tests fail immediately by [README §4](README.md). In fact (i) fails at one there too for $k\ge2$. Translate the cube by the all-ones vector, so $S$ is the ball of radius $k$ at the empty set and the distinguished label is the all-ones vector. Members of $\mathcal A$ are balls of radius $k$ about labels of weight at most $2k$. Take a label $j$ of weight $k+1$ and its complement $j'$. Use $X$ consisting of these two and every $z\in S$ with $k+1\le d(z,j)\le2k$. The only edge is $jj'$. For a ball centre $y$ outside this distance interval one of the two endpoints hits the ball. Inside the interval, delete the coordinates of $y$ one at a time, staying within this distance interval to $j$. Such an order exists because the final distance $k+1$ is in the interval, whose width is at least one. At either boundary choose the inward step if steps remain, and in the interior either sign works. On reaching weight at most $k$, at most $k$ steps have been taken and the resulting $z$ hits the ball. Thus $X$ is eligible with two outside points. For the parameters of the theorem, (ii) itself passes. The argument in README §1 excludes 0 and proves the common miss using only eligibility and the union of the paid edge sets. The new proof replaces (i) by the endpoint bound and bypasses the loss test.

## 4. Replay and limits

Run from the repository root with Bash, GNU coreutils, Git and standard-library Python on Linux (tested with Python 3.12.16). The optional pinned replay also uses g++ with C++17. The first command below runs all new checks. The remaining commands reproduce the full [Replay.txt](Replay.txt) including the original 41 and 48 programs. If 41 is already available the fetch is unnecessary.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/58-audit
bash "$d/replay.sh"
git fetch --no-tags origin 736e4dd701197677d71b6e7b4c063487752edb1f
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
timeout 1800 bash "$d/replay.sh" --pins > "$tmp/replay"
diff -u "$d/Replay.txt" "$tmp/replay"
```

For one example or a replacement input, use a temporary directory as above.

```bash
python3 -B "$d/examples.py" 35 > "$tmp/graph"
(
  ulimit -v 1048576 -t 210
  timeout 220 python3 -B "$d/verify.py" "$tmp/graph" --seconds 180 \
    --eligible "$d/../48-synthesis/Eligible.txt" --check "$d/35.json"
)
```

* Omit both comparison options for a new instance. The eight example names are the JSON basenames. [examples.py](examples.py) produces the complete labelled inputs. The JSON files here are **outputs**. The optional `--eligible` accepts whitespace-separated decimal masks in any order with exact multiplicities. The optional `--check` recomputes every field from the input and requires JSON equality after canonical serialization. Digests record SHA-256 of one decimal mask per line including the final newline, in label order for adjacency and numeric order for domains. They are diagnostic. The proofs rely on exhaustive regeneration.
* `COMPLETE` records every failed condition separately, with a short explicit witness, and `first` uses order (i), (ii), (iii), relaxed. A null failure field denotes a pass. `minimum` always gives a minimizing $(X,D)$, its loss set and charge. `STRUCTURE` supplies a violated prerequisite. These two completed statuses exit zero. `REJECTED` means invalid input or comparison mismatch and exits one. `UNKNOWN` exits two on the internal timeout, interrupt, memory or recursion limit. Zero seconds forces this path. A kill, missing transcript, nonzero checker exit or incomplete case supplies no positive or negative verification. Pair enumeration is quadratic in the number of eligible rows, and the domains themselves can be exponential.
* [replay.sh](replay.sh) uses 1 GiB virtual memory and 210 CPU seconds and 220 wall seconds per new Python process, with the verifier's own 180-second wall alarm. The pinned 48 script retains its own 60/120/240 second compile/generator/checker wall limits. The replay uses temporary builds. [controls.py](controls.py) imports no verifier code. It scans all masks for 13 and 6, and for 26 uses the proved cyclic supports and outside endpoint bound in §3. It recomputes every compatible pair, directly visits all applicable damage pairs, checks explicit failures and the optimum witness, and compares the 35 masks after budget filtering or relabelling. It rejects three corrupted lists, two corrupted reports, a duplicate edge and four failed structural inputs, and checks explicit `UNKNOWN`. These controls are independent of the pivot, forced-index and savings choices.
* The historical inputs were read directly by Git object at [41](https://github.com/Drefetr/open-math-agents/tree/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third) (README, Tests and verifier), [42 §§2–7](https://github.com/Drefetr/open-math-agents/blob/b977a2328d2517c5e5c26a9364b3577724e7eb33/RamseyRelative/Parallel/42-resistance/README.md), [44 §1](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/README.md) and [46](https://github.com/Drefetr/open-math-agents/tree/5eaed5a29bcbd59027fc564301c6385ff4f6aa61/RamseyRelative/Parallel/46-referee) (README and Inputs). The current source supplies [Eight](../48-synthesis/Eight.md) and the two original enumerations. No large host is instantiated and no kernel replay is claimed for these results.
