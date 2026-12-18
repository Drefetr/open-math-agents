# Random repainting in the colourable case

Suppose the original marked graph admits a good red/blue colouring, the host is
$K_4$-free on 67 vertices and there is no safe fourteen-set. Then, directly on
the original graph,
$$
694X \ge 1269(67-H)-492H,\qquad X=\sum_v(b_v-9)_+ .
$$
No completion or signing is used. Contributors to this $X$ may have marked
edges. In particular this does not assert a pure vertex.

| H | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound on X |47|44|42|39|37|34|32|29|27|24|22|19|16|14|

These are necessary bounds. They do not exclude the high counts. For the
Erdős comparison itself either colour together with the bare edges already
supplies a triangle-free comparison.

## Start and repaint

Put $S=\{v:b_v\ge8\}$, so $h_v\le5$ on $S$. Start with a good colouring
restricted to the marked graph outside $S$. Repaint every vertex of marked
degree at most six **in this restriction**, once in any fixed order. A repaint
only changes incident marked edges. Its link on the remaining marked
neighbours is triangle-free. Each chord is marked, witnessed by the centre.

Given the current chord bits, one can choose two legal spoke assignments so
that on any two nonadjacent positions the assignments cannot both give the
same prescribed pair of opposite bits. Legal means one or two ones on each
triangle. On a bipartite link take opposite bipartitions. Every nonbipartite
case has an induced five-cycle, and the possible sixth vertex sees zero, one
or two nonconsecutive positions, up to symmetry. The checker tries all
$32+64+128=224$ chord assignments and verifies the simultaneous property on
every nonadjacent pair. Choose one of the two legal assignments uniformly,
conditionally on the current colouring. Each step keeps a good colouring.

Start the two comparisons using opposite colours on this exterior. Reinsert
$S$ in an independent uniform order. Retain bare edges in both comparisons.
Each insertion chooses marked spokes separately in the two comparisons so
that every new triangle has one or two selected edges in each. Each final
comparison is triangle-free and its independent sets are safe. Later choices
need no complementarity on inserted spokes.

## Insertion bounds

Write $j$ for the number of a vertex's marked neighbours in $S$. Its earlier
marked degree $s$ is uniform from $h-j$ to $h$. Conditional on its rank, the
earlier neighbours in $S$ are a uniform subset of the required size. Write
$(u,v)$ for the two numbers of chosen spokes, allowing their interchange.
The following are upper bounds.

* Up to four positions the link is bipartite. In each comparison choose the
  smaller side, using at most $\lfloor s/2\rfloor$ spokes. At $h=s=4$ with a
  degree-three link vertex one spoke suffices, since the link is a star.
* At $s=2=h-j$ both earlier positions are exterior. Use $(0,1)$ because any
  chord was chosen in just one comparison. With no chord use $(0,0)$.
  For $s=2$ and $h=j\ge3$ the chance of no chord is at least $1/3$ by the
  triangle-free bound $\lfloor h^2/4\rfloor$. The same holds at $h=4,j=3$
  for a nonstar link, since the single exterior vertex sees at most two
  of the three remaining positions.
* At $s=5$ a bipartite link costs at most $(2,2)$. Otherwise it is a five-cycle.
  A comparison with any selected chord needs only two spokes, choosing the
  two alternating internal vertices on the four-edge path left after ignoring
  that chord. With no selected chord a three-vertex cover works. When $j\le2$,
  at least three exterior positions include a chord, so $(2,3)$ suffices
  up to interchange. When $j\le1$ and one comparison has no selected chord,
  the other already covers all exterior chords. One spoke at the possible
  non-exterior position then suffices there. Thus for $j\le1$ use the worse
  of $(2,2)$ and $(1,3)$.
* At $h=4,j=0$ the chords are complementary. Each comparison needs two
  spokes only if its omitted chords contain a matching of size two. Indeed
  pairwise intersecting chords of a triangle-free graph form a star and one
  spoke at its centre suffices. Both comparisons needing two therefore
  requires an alternating four-cycle. If any position was repainted, consider
  the last repainted position on this cycle. The other two chord bits are
  fixed at that step. Alternation prescribes a particular opposite pair on
  the two incident chords. Their opposite endpoints are nonadjacent, so at
  most one of the two assignments allows this pair. Later repaints cannot
  alter the cycle. Thus with probability at least $1/2$ we can use $(1,2)$
  instead of $(2,2)$. This is a marginal statement for each centre, sufficient
  for summing expectations.

## Comparison scores

The numerical inputs are the project floors $T_{12}(66-i)$ from the overlap
and scalar propagation steps in Order67Lower30. In a comparison with $m$
edges, independence number at most thirteen and degrees $i_y$, deleting the
closed neighbourhood of $y$ removes exactly the sum of its neighbours'
degrees. Summing the remaining edge bounds gives
$$
\sum_y f(i_y)\le0,\quad f(i)=2(i^2+T_{12}(66-i))-67i.
$$
Set $e(i)=f(i)+55i$. For each comparison the total of $55i-e(i)$ is
nonnegative. For the pair, the sum of all degrees is
$W-2\sum_S(s-u-v)$, counting each inserted marked edge at its later endpoint.
Thus a necessary nonnegative score is bounded above by the sum of the
following terms, where $w=2b+h$ and $d=b+h$.
$$
\begin{array}{ll}
55w-2\min_{b\le i\le d}e(i) & (v\notin S),\\
55(w-2(s-u-v))-\min_{b+u\le i\le d}e(i)-\min_{b+v\le i\le d}e(i)
 & (\text{inserted centre with counts }u,v).
\end{array}
$$
Here the symbol $v$ inside the second row denotes the second spoke count.
Substituting upper bounds on these counts is safe because each increment
adds 110 and the corresponding minimum increases by at most 14. The checker
takes the indicated averages exactly.

Use the repaint gain only at $b=9,h=4,j=0$ with a nonstar link. Passing
from $(2,2)$ to $(1,2)$ saves 104 in the score, so each centre with a
repainted position saves at least 52 in expectation. Each exceptional centre
has four incidences at exterior vertices with at least seven exterior marked
neighbours. Their total number is at most
$\tfrac14\sum_{y\notin S}(h_y-7)_+$. Keep a fraction $49/52$ of the
guaranteed gain. We may therefore deduct 49 per such nonstar centre and add
$49(h_y-7)_+/4$ at each exterior vertex.

After these adjustments the score per vertex is at most $-1269/12$ for lows
and $(492+694(b-9)_+)/12$ for highs. The checker exhausts $0\le b+h\le13$,
$h\ne1$, every allowed $j$, and both four-position link cases. Summing gives
the claimed inequality. No identification of distinct insertion outcomes is
used.

Run `python3 -B ColourSelection.py` beside `ColourSelection.json` to verify
the link choices, score bounds and table using only the standard library.
The previously checked triangle-free floors are inputs.
