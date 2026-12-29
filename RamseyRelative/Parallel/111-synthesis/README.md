# Round 8 · Ramsey comparison at a first failure

**The unrestricted comparison for $K_4$-free graphs is proved through safe cap twelve. The all-cap theorem remains open.** The supporting argument combines paper proofs and finite checks. Several graph constructions are proved separately in Lean.

This is checkpoint 111, following [Round 7 at 94](https://github.com/Drefetr/open-math-agents/tree/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis). It reconciles 95–110 in order, including all eight supplementary commits. The [immutable input list](Sources.json) and [verification instructions](Checks.md) let a fresh checkout reconstruct the research tree without merging any stream.

## Main results

* [Bridge](Bridge.md) gives the proof status, assumptions and first missing implication. Writing $M(r)=R(3,r+1)-1$, the new Lean bound $M(2p+1)\ge2M(p)+p+6$ for $p\ge3$ contradicts the last equality under the six-constraint hypotheses of [65 §1](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md). A general failure has not been reduced to these hypotheses.
* [Domains](Domains.md) extends the unsignable order ceiling to 86 at rank fourteen and proves stronger ceilings when at most one point has marked degree below five. A minimum-marked first failure at thirteen must have at least seven vertices with no marked neighbour. A spanning marked first failure therefore needs cap at least fourteen.
* [LossNine](LossNine.md) rules out loss nine at thirteen for every full hit with supported-link cover and for every ambient pair return. It uses both signs at the same extremal order. [Bridge111.lean](Bridge111.lean) proves the final signing step. The general two-rank gap is still open.
* [Returns](Returns.md) combines support deletion, exact repeated ownership and mark trimming on one graph. At the three-rank loss-fourteen boundary with four roots and three further deletions it forces at least 21 surviving marked spokes under the stated hypotheses.
* [Width](Width.md) gives a rank-thirteen construction with $M(b+13)\ge M(b)+86$ for $b\ge13002$. Any remaining sixteen-cut has smaller rank thirteen, $68\le M(13)\le71$ and other rank at most 12843. For whole marked components at minimum marks at least seventeen separator labels are required. Four mutually anticomplete nontrivial marked components require **69 distinct outside contacts** for every tuple of tops by [Bridge §4](Bridge.md).

The next priority is to force an affordable joint return or a strict decrease in marks on an actual minimum-marked host. The strengthened obstructions are necessary conditions. They do not give a selection theorem.

## Assignment inventory

| Stream | Pinned head | Result used or audited |
|---|---|---|
| [95-spanning](https://github.com/Drefetr/open-math-agents/tree/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning) | `4a55c30ecd` | At order equality a cover label needs an intrinsic lift. Triangle transversals control simultaneous exchanges. |
| [96-split](https://github.com/Drefetr/open-math-agents/tree/89d869220e95574c8cf13ca54e847231ba08fdf4/RamseyRelative/Parallel/96-split) | `89d869220e` | The bare-spoke requirement repairs literal coverage. The two pentagons use the stronger full-cost equality. |
| [97-owners](https://github.com/Drefetr/open-math-agents/tree/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners) | `4984940d2c` | Score rounding and the owner test give least marked support under universal three-copy restoration. |
| [98-trim](https://github.com/Drefetr/open-math-agents/tree/c01821ebf4fa5b40f9980694602665ee383622a9/RamseyRelative/Parallel/98-trim) | `c01821ebf4` | Original mark density and exact trimming yield floors 28 and 23 for the stated four-root cases. |
| [99-support](https://github.com/Drefetr/open-math-agents/tree/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support) | `1b27b1d5e1` | Support expansions can save unboundedly over literal record hits. The examples do not establish extremal necessity. |
| [100-sites](https://github.com/Drefetr/open-math-agents/tree/dfee4061f029d061bbf950d27d60b5597b1ca2b0/RamseyRelative/Parallel/100-sites) | `dfee4061f0` | Four groups admit 21 sites for three ranks, with gain 17. The five-group positive gain is 20. |
| [101-exchange](https://github.com/Drefetr/open-math-agents/tree/e935f464c152b6a3ce83615ce058c4e3ea31f6c3/RamseyRelative/Parallel/101-exchange) | `e935f464c1` | Common bare insertions, switched witnesses and the balanced-pair obstruction distinguish literal hits from paid cost. |
| [102-pentagon](https://github.com/Drefetr/open-math-agents/tree/87461317f12a1d40820b10c28f07996d392c6a3e/RamseyRelative/Parallel/102-pentagon) | `87461317f1` | The prescribed six-label weak link is excluded under the maximum-bare secondary choice. |
| [103-incidence](https://github.com/Drefetr/open-math-agents/tree/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence) | `3c293b9f77` | Incidence gives expensive matchings. At zero doubles some link supplies three disjoint expensive edges. |
| [104-deficit](https://github.com/Drefetr/open-math-agents/tree/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit) | `d2b64b32be` | Absolute unsignable ceilings of 59 at twelve and 71 at thirteen settle comparison through twelve. |
| [105-separator](https://github.com/Drefetr/open-math-agents/tree/017da27b384618d4603dd14b6b9396c631d10e5c/RamseyRelative/Parallel/105-separator) | `017da27b38` | Fifteen separator labels are impossible even with marked incidences. |
| [106-unequal](https://github.com/Drefetr/open-math-agents/tree/43a761f6e77e9e31eb297e48a1c09564e4df1df8/RamseyRelative/Parallel/106-unequal) | `43a761f6e7` | The path merge gives a 77-point increment at rank twelve and excludes twelve as the smaller rank at a sixteen-cut. |
| [107-balanced](https://github.com/Drefetr/open-math-agents/tree/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced) | `b5aa8ef152` | The balanced gain is proved in Lean for every starting rank at least three. It closes the residual of 65. |
| [108-nine](https://github.com/Drefetr/open-math-agents/tree/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine) | `b21e31e471` | The two-rank gain of nine extends through starting rank ten. At eleven a failure needs order 58 or 59. |
| [109-restore](https://github.com/Drefetr/open-math-agents/tree/cbeaebbef7a85373331f766f4b5b2f57dee77eae/RamseyRelative/Parallel/109-restore) | `cbeaebbef7` | Lean proves the actual graph restoration and exact mark accounting with explicit first-failure hypotheses where needed. |
| [110-prepared](https://github.com/Drefetr/open-math-agents/tree/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared) | `c49d28aa29` | Lean realizes the prepared two-edge merge and proves the reusable tree rules for the project’s Ramsey function. |

No finite-order stream, verified endpoint or existing certificate was changed. Nothing here settles the case of graphs containing a four-clique.
