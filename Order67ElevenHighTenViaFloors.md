# Eleven highs at ordinary independence ten

Let $G$ be a $K_4$-free graph on 67 vertices with ordinary independence ten, exactly eleven highs, and no safe fourteen-set. Write $b$ for bare degree, $c$ for the number of bare low neighbors, and $\ell$ for ordinary low degree. For an independent set of rank $r$ and high width $j$, let $W$ be the sum of bare contacts at omitted vertices, capped at two per vertex. Local independent sets of ranks nine and ten have $W\ge52$ and $W\ge63$ respectively. [Checked floors](Order67ElevenHighThirteenInitial.lean) · [Earlier written proof](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-ten>)

## At most seven spokes

An independent low nine fails the rank-nine floor if local. Any enlargement to rank ten has width at most two and raw cap 60. Thus low independence is at most eight and every high has $c\le8$. A grade-ten bare neighborhood is maximum, so every ordinary neighbor of its center is bare. Its bare sum after the centered loss bounds $c$ by five. [Initial bounds](Order67ElevenHighTenInitial.lean)

If an eight-spoke high has any ordinary neighbor outside its bare low eight, adjoining it gives an independent nine-set of width at most one. A local nine has raw cap 50, and a ten successor retains at least seven bare lows with width at most three, giving centered cap 60. Every eight-spoke high is therefore pure of ordinary degree eight and isolated among the highs.

These bounds give $b+c\le16$. The bare nine of a $(9,7)$ high fails the rank-nine floor. An enlargement to ten has width at most four and keeps at least six low bare neighbors and eight bare neighbors in all. Combining the raw budget and the marked spoke budget gives

$$2W+q+(p-2)\le10r+22+4j,$$

where $q$ counts retained low bare neighbors and $p$ counts all bare contacts at the center. The rank-ten floor forces equality, including $b+c=16$ at all four chosen highs. Each then has bare degree at most nine, since grade ten has at most five spokes. The centered raw cap is at most $30+36-6=60$. This rules out $(9,7)$, leaving $b+c\le15$ away from the eight-spoke highs. The isolated-eight chain from independence eleven and twelve now rules out every eight-spoke high at independence ten. [Grade-seven reduction](Order67ElevenHighTenEightExit.lean) · [Checked seven-spoke cap](Order67ElevenHighTenGradeBounds.lean)

## Grade nine and grade ten

At grade nine, two nonadjacent nonbare ordinary neighbors could join the bare neighborhood to form an independent eleven-set. The nonbare ordinary neighbors are therefore a clique, of size at most two by $K_4$-freeness. Together with purity at grade ten, this gives ordinary degree at most eleven at either grade. [Ordinary degree bound](Order67ElevenHighTenGradeBounds.lean)

Suppose a seven-spoke high $v$ is bare adjacent to a high $u$ of grade nine or ten. Let $A$ be the independent eight-set consisting of $u$ and the seven bare lows of $v$. The combined bound excludes every ten-set with at most four highs and at least six retained lows, or with at least five retained lows and a high bare contact at $v$. It follows that $A$ dominates, its low portions of private fibers are cliques, and each mixed private pair is adjacent. No private fiber contains an independent triple. For a fiber with $h$ high private outsiders the total size $f$ satisfies $5f\le10+3h$. The ordinary degree sum at $A$ is at most 102, and $v$ contributes six units of excess. The ordinary private count is then at least 22, whereas the fiber weights allow at most 21. Thus no such bare edge exists. A grade-ten high would need a seven-spoke high neighbor in its bare ten-set to reach floor 63, so grade ten is excluded. [Checked neighbor and grade bounds](Order67ElevenHighTenSevenNeighbor.lean)

## Lean replay

Use Lean 4.33.1 with the pinned Mathlib. The four new modules ending in Initial, EightExit, GradeBounds, and SevenNeighbor follow the checked independence-eleven and independence-twelve packing modules. They use only the standard Lean axioms. [Toolchain pins](Erdos%20151%20Research%20Results.md)
