# Order 67 verification consumer

Import `order67_lean.review.Order67Review`. The namespace is `Erdos151.Order67.Review`. Run `LEAN=/path/to/lean python3 -B order67_lean/review/check.py` at repository root with Lean 4.33.1. This rebuilds only the transitive source imports and exercises both floors in Consumer.lean.

* Theorem `data` uses the concrete Round 13 rows and proven prices. Early still requires the private table, position census, star coverage and row certificate. Theorem `original27` applies at 30 or more original highs.
* Theorem `inputs` uses Failure.generic for both orders. Late includes two enumerations, three Hall tests, two region bounds and the remaining geometry. Theorem `assemble` still needs the original lower bound and the reduced exclusions as well as Early and Late evidence.
* For a witness omitting r active vertices with 1 ≤ r ≤ 8, each omitted vertex has at least 9−r neighbours in the support. Theorem `omittedGain` obtains eight extra units of excess. Theorem `span32` needs only K₄-freeness, order floor 27, active size at most 35, individual excess at least 14 and induced excess at most 20. It makes no assertion for nine omissions. Theorem `small32` combines this with individual density and PathRank.LocalTables, both still explicit.

Neither the price table nor this consumer proves exhaustiveness of the unlabelled link catalogue.
