# Packing at order 67

The main research branch proves effective bare-contact floors of 52, 63, 74 and 84 at nine through twelve anchors. These are lower bounds for ordinary locally maximal independent anchor sets in a four-clique-free graph on 67 vertices with no safe fourteen-set. A vertex outside the anchor set contributes the number of incident bare edges into it, capped at two. An edge is bare if it belongs to no triangle. This companion supplies an alternative proof of the eleven-anchor floor and connects the research statements to the prepared upstream reductions. [Research floor at nine](Order67NineAnchorVerifiedFloor.lean) · [Research floor at eleven](Order67ElevenAnchorVerifiedFloor.lean)

| Source | Contribution |
| --- | --- |
| `NineAnchorUpstream.lean` | Converts the research floor and tight-residue implications into the nine-anchor submission statements. |
| `ElevenAnchorCatalogueUpstream.lean` and `ElevenAnchorRemainingUpstream.lean` | Translate physical catalogue membership and the remaining residue shapes into the eleven-anchor submission statements. |
| `Order67ElevenAnchorTwoActive.lean` and `Order67ElevenAnchorRepeatedPairs.lean` | Bound the residue order when private groups of size three leave few anchor links active and when all groups have size two or three. |
| `ElevenAnchorSixNineUpstream.lean` | Carries the complete six-vertex, nine-edge graph exclusion into the corresponding submission statement. |
| `Order67ElevenAnchorTwoOnes.lean` | Excludes a five-vertex residue with two size-one groups and nine size-three groups. |
| `Order67ElevenAnchorOneTwoTwo.lean` | Excludes a five-vertex residue with one size-one group, two size-two groups and eight size-three groups using repeated pairs, ordinary uniqueness and triangle-freeness. |
| `Order67ElevenAnchorLinkFloor.lean` | Applies the link bounds and the six-vertex results to all 52 catalogue rows with effective score at most 73. |
| `ElevenAnchorLinkFloorUpstream.lean` | States the floor of 74 using the original upstream smaller-terminals hypothesis. |

The numbered score bounds and progressively shorter profile lists record the intermediate results. The private-helper rename in `Order67ElevenAnchorLinkCaps.lean` resolves a name collision with the ten-anchor file under their shared imports. The helper types and proof bodies are preserved.

Use Lean 4.33.1 and the Mathlib revision pinned by the upstream catalogue. The reproducible direct replay uses research commit `f56967de4577a25b182f22ca1d518cb1da7f59df` together with the companion sources. The later research commit `0adcbda8584a262597f15efc252b5a7991b7d35a` adds the finite-check proof of 74 and applies the verified floors to the degree-five atlas. Stage the relevant preparation reductions for any companion file with an `OMAReductions` import. The fork's preparation branches contain the source files for upstream submission. [Nine-anchor batch](https://github.com/Drefetr/open-math-agents/commit/db629bb8f13bc16967f70627c6c37d6016cba44f) · [Eleven-anchor cases](https://github.com/Drefetr/open-math-agents/commit/c270ebb358eed591adaf4baae51995153de82747)
