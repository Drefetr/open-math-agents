# A degree-eight root with five bare neighbours

Let x be active, with b = 5 and h = a = 8. Suppose deleting x permits a good colouring of all surviving original marked edges, but the graph before deletion has no good colouring. No special choice of the good colouring is needed. Write B for the five bare neighbours and Y for the eight marked neighbours of x. In terms of the original w = d + b and W = Σ w, the following bound holds.

    W ≥ 1002 + 2 Σ_{y in B} w(y) + Σ_{y in Y} w(y).

The input about the marked link F on Y is precisely that its independence number is at most four, its minimum degree at least two and its edge count at least ten. These are the usual critical link bounds, since a witnessing minimal obstruction uses all eight marked spokes of x. Adding actual edges of F preserves all three conditions. The link is triangle-free by K₄-freeness.

## The link calculation

Colour the actual edges of F with the colours of any good colouring after deleting x. There can be no split of Y into red and blue spoke positions avoiding red chords inside the red part and blue chords inside the blue part. Otherwise the split extends the colouring to x.

For each prescribed colour c, consider all balanced bipartitions D₁,D₂ into two four-sets of Y such that all chords of colour c cross the partition. Let their score be

    T₁₂(61−|D₁|) + T₁₂(61−|D₂|) − e_F(D₁) − e_F(D₂).

Here T₁₂ is the certified edge floor for triangle-free graphs of independence number at most twelve. The two colours each admit such a bipartition. The sum of their maximum scores is at least 994. This finite result holds for every nonextendable chord colouring.

One may use the actual F or a maximal triangle-free completion. On completion assign either colour arbitrarily to each added chord. Any extension of these extra requirements would still extend the original colouring. Both the crossing requirements and the edge penalties in the score can only get stricter. The finite check enumerates all qualifying graphs without requiring maximality.

## Summing over each partition

For each colour i take the comparison of bare edges and marked edges of colour i after deleting x. For this comparison choose a maximizing partition for the *opposite* colour. Delete B and one part D of that partition. An independent set in the residue is safe, since each original triangle has both colours. It extends safely by x because the only possible neighbours of x it contains are in the other part, and every actual chord there belongs to comparison i. Its size is therefore at most twelve. The residue is triangle-free of order 61−|D| = 57.

Write pᵢ(y) and mᵢ for the comparison degrees and edge count before deleting B and D. There are no edges from B to B or Y, since their spokes at x are bare. Every actual edge inside D has colour i. The exact edge count gives

    mᵢ ≥ T₁₂(61−|D|) + Σ_{y in B} pᵢ(y) + Σ_{y in D} pᵢ(y) − e_F(D).

Add the inequalities for both parts and both comparisons. The two degree sums at y are w(y)−2 for y in B and w(y)−1 for y in Y. Also 2(m_red+m_blue) = W−36. Hence

    W−36 ≥ 994 + 2 Σ_{y in B} (w(y)−2) + Σ_{y in Y} (w(y)−1).

This is the stated inequality. The partitions for the two comparisons need not agree.

## Replay

Compile BipWidth.cpp with g++ -O3 -std=c++17 and run it with assertions enabled. The generator adjoins a new vertex with any independent neighbourhood, covering all triangle-free graphs by induction. It merges graphs only after an explicit adjacency-preserving bijection. On each qualifying eight-vertex graph it tests all binary chord assignments up to swapping colours, checks every split for extendability and scans all balanced bipartitions up to swapping the two parts. Seven graphs admit nonextendable assignments. Of the 89 assignments up to colour swap, 88 give score sum 996 and one gives 994. Only the full Wagner link attains 994. There is no assumption that all locally possible assignments arise globally.
