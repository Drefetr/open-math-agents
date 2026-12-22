# Grade reduction for ten highs at ordinary independence nine

Suppose $G$ is $K_4$-free on 67 vertices with exactly ten highs, ordinary independence nine, and no safe fourteen-set. Write $b$ for bare degree and $c$ for bare low degree. Every ordinary degree is at most thirteen, $b\le9$, and the checked seven-low enlargement gives $c\le6$. A maximum nine has effective floor 52. This argument proves $b\le8$ and $c\le5$ at every grade-eight high. It uses the checked floor and the same ordinary private-fiber count as the nine-high grade theorem. [Six-spoke bound](Order67SevenLowSpokes.lean) · [Effective floor](Order67NineAnchorVerifiedFloor.lean) · [Nine-high grade argument](Order67NineHighNineViaFloors.md)

## A high of grade at least eight has no six-spoke bare high neighbor

Every grade-nine high is pure and has ordinary degree nine. Any other ordinary neighbor would be anticomplete to the bare nine and could join it. For a grade-eight high the extra ordinary neighbors form a clique for the same reason, since two nonadjacent extras would extend the bare eight to a ten. This clique has size at most two by $K_4$-freeness. Thus a high of grade at least eight has ordinary degree at most ten, and at most eight ordinary low neighbors because $b\le9$ and $c\le6$.

Suppose a high $u$ of grade at least eight is bare to a high $p$ with six bare lows $C$. Write $L$ for the lows and put $K=L\cup\{u\}$, of order 58. The set $A=C\cup\{u\}$ is independent. The induced graph on $K$ has no independent nine, since such a nine has width at most one and raw cap 49.

There is an enlargement of $A$ within $K$ preserving $u$. Otherwise $A$ dominates $K$, and every private fiber at a low anchor is a clique of size at most two. The fiber at $u$ has at most eight members by its low degree bound. The ordinary degree sum of $A$ in $K$ is at most $6\cdot12+8=80$, since each member of $C$ sees the omitted $p$. The 51 dominated outsiders force at least $102-80=22$ ordinary private vertices, exceeding the capacity of 20. Therefore we obtain an independent eight $J$ in $K$ keeping $u$ and at least five of $C$.

Every omitted high sees $J$. The mark $p$ sees $u$, and appending any other missed high would give a nine of width two and raw cap 53, with centered excess at least four at $p$. Write $d_H(u)$ and $d_L(u)$ for the ordinary high and low degrees of $u$. There are nine omitted highs, of which $9-d_H(u)$ miss $u$ and thus see the seven low anchors. The low anchors also send at least five contacts to $p$, which sees $u$. Thus the degree sum of $J$ within $K$ is at most

$$
7\cdot13-5-(9-d_H(u))+d_L(u)=77+\deg_G(u)\le87.
$$

The eight $J$ is maximum in $K$ and its 50 outsiders all meet it. If $q$ of them are ordinarily private, their incidence count gives $q\ge100-87=13$ and their total capacity is at most 16. The ambient degree sum of $J$ is at most $7\cdot13+10=101$. Hence at most $q+1$ contacts go to omitted highs. At least six go to $p$, and each of the eight others sees $J$. If $s$ of those eight have a single ordinary contact to $J$, then $q+s\ge21$.

A high with a single contact at an anchor must see every private holder of that anchor in $K$. If the anchor is low, a holder swap keeps $u$ and at least four of $C$. Appending a missed high after that swap gives raw cap 53 with at least three excess at $p$. If the anchor is $u$, the swap produces a low eight and appending a missed high gives raw cap at most 49. Both violate floor 52. Thus a full fiber allows zero single-contact highs by $K_4$-freeness. A singleton fiber allows at most two, because its high holders are independent and three could replace the anchor to give an independent ten. An empty fiber allows at most five because these high holders induce a triangle-free graph with independence at most two. With $16-q\le3$ missing slots, $s\le2(16-q)+\lfloor(16-q)/2\rfloor$. Therefore $q+s\le20$, a contradiction.

## Excluding bare grade nine

Take the bare neighborhood of a putative degree-nine high $u$, and let $t$ be its width. Since every selected high has at most five low spokes by the preceding lemma, the marked cap is $65-2t-(9-t)=56-t$. The raw cap after centered excess is $45+4t-7=38+4t$. Together with the floor these force $t=4$.

Let $p$ count grade-nine chosen highs and $k$ count grade-eight chosen highs. The raw cap, even allowing grade seven at the other chosen highs, gives $52\le46+2p+k$, so $2p+k\ge6$. At a local nine the ordinary terminal budget is 19. Pure grade-nine anchors use five units each from their intrinsic degree deficit and smaller private fibers. Grade-eight anchors use at least three units each from their ambient degree bound of ten. The mark uses seven excess units, giving $5p+3k\le12$. This is impossible with $2p+k\ge6$. Thus $b\le8$. [Ordinary terminal budget](Order67OrdinaryTerminalBudget.lean)

## Grade-eight centers have at most five bare lows

If a grade-eight center $u$ had six bare lows, its bare eight would have width two. It cannot be local because the center contributes six excess units against the rank-eight ordinary allowance of two. Its maximum nine successor has width at most four and retains at least seven bare neighbors. The raw cap after centered excess is $45+3j-5$, so the successor must select exactly four highs, each of grade eight. None can be a bare neighbor of the six-spoke center by the first lemma. It therefore retains at most six bare neighbors of $u$, a contradiction.

Lean verifies the three reductions above, including `nine_bare_grade_le_eight` and `nine_grade_eight_spokes_le_five`, with only `propext`, `Classical.choice`, and `Quot.sound`. The checked ordinary low-degree argument then excludes grade eight. The resulting theorem `nine_bare_grade_le_seven` has the same axiom audit. Its source has SHA-256 `23aac46b559005a3edf37bd1df3eed227f29a78d80130bd804ee2e1335656fd3` in UTF-8 with LF endings. [Checked grade reductions](Order67TenHighNineGrades.lean) · [Checked grade-seven cap](Order67TenHighNineEight.lean) · [Low-grade finish](Order67TenHighNineLowGrades.md)
