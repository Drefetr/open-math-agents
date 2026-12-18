# Order 67 · No centred exchange at weight ten

Assume the [44-high hypotheses](Order67Exclude44.md). At any core ten v with s = 10 let S be its link and R the twelve remaining positions. By [the forty-walk bound](Order67TenWalk.md) each member of S is a core nine with four private bare neighbours among the highs. Its ambient degree is consequently 13. In particular every ambient edge inside the lows touching S is a core edge and is marked.

**For every u in R, the contact set C = N(u) ∩ S contains two vertex-disjoint edges.** We already know it contains an edge by enlargement. Suppose each edge of C meets x in C. Then replace x by u in S. This is safe since the remaining neighbours of u in S are independent and every incident low edge touching S is marked. Adjoin all four private neighbours of x. None sees a remaining member of S by privacy. None can see u either, since ux is an edge and the four anchor edges are bare. These four vertices are independent even in the ambient graph, producing a safe fourteen-set. Thus C has no such centre. If every two edges met, they would share a common centre or form a triangle, and C is triangle-free.

Consequently |C| ≥ 4 for each of the twelve vertices. Counting edges out of S gives

    48 ≤ Σ |C| = 90−10−2t = 80−2t.

Hence t ≤ 16, and at equality every u has precisely four contacts. Each u has residual degree at most 4, 5 or 6 according as its core degree is 8, 9 or 10. Since B ≤ 24 and e = 12 + B/2 + t − 10, we obtain e ≤ 30. At e = 30 necessarily B = 24 and t = 16. The separate lower bound e ≥ 28 forces t ≥ 14 and B ≥ 20.

This deduction is mathematical, using the computer-assisted prior results. It applies at any ten of weight ten without an extremal convention.
