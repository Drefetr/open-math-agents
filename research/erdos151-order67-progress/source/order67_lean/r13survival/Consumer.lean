import order67_lean.r13survival.Small

namespace Erdos151.Order67.R13
open Reduction Exterior41

variable {G Q : Host} {rows : List Row} {r : Rate}

example (h4 : K4Free G) (c : Certificate rows) (sign : PositiveRates r) :
    Survival G rows r := survival_of_certificate h4 c sign

example (h4 : K4Free G) (c : Certificate rows) (sign : PositiveRates r) :
    ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Starts Q → Covers (book rows r) Q :=
  survival_of_certificate h4 c sign

example (h4 : K4Free G) (c : Certificate rows) (sign : PositiveRates r)
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (prices : Nonpositive (book rows r)) : Inputs G (book rows r) :=
  joinInputs groups failure (survival_of_certificate h4 c sign) prices

example (k : K4Free Q) (m : Minimal Q) (caps : AllCaps Q) (starts : Starts Q)
    (c : Certificate rows) (x : V) (hx : support Q x) : row Q x ∈ rows :=
  c.member k m caps starts x hx

example (k : K4Free Q) (starts : Starts Q) (sign : PositiveRates r) :
    Reciprocal Q (offers Q r) := reciprocal k starts sign

example {x y z : V} (k : K4Free Q) (starts : Starts Q)
    (h : missing Q x y z) : spare Q y x z := missing_spare k starts h

-- Maximal common count and decimal digits. Sixteen copies would carry.
example : common (pack 4 (encode [4,4,4,4,4,4,4,4]) 9 9) = 8 ∧
    supply (pack 4 524288 9 9) = 9 ∧ demand (pack 4 524288 9 9) = 9 ∧
    encode (List.replicate 16 0) = encode [1] := by decide +kernel

-- The first real filtered row contains two groups of four equal tokens.
example : links [1700,1700,1700,1700,104860900,104860900,104860900,104860900] = 20 ∧
    links [1700,1700,1700,104860900,104860900,104860900,104860900] ≠ 20 := by decide +kernel

example : forbidden 3 0 ∧ forbidden 4 2 ∧ ¬ forbidden 4 3 := by
  unfold forbidden
  decide +kernel

#print axioms retained
#print axioms Strong.codegree
#print axioms light_codegree
#print axioms Diamond.light_common
#print axioms Diamond.seed_light
#print axioms endpoint
#print axioms triangle_test
#print axioms recolour_test
#print axioms Sieve.actual_survive
#print axioms SieveTest.nonempty
#print axioms scan_twelve
#print axioms loss_le
#print axioms loss_eq_cost
#print axioms preliminary
#print axioms crossing_edges
#print axioms small_trigger
#print axioms eight_trigger
#print axioms disappearance
#print axioms Remains.survives
#print axioms screens
#print axioms missing_spare
#print axioms reverse_offer
#print axioms decode_edge
#print axioms compatible_edge
#print axioms row_length
#print axioms reciprocal
#print axioms row_links
#print axioms row_net
#print axioms covers_of_raw
#print axioms Match.mem_prune
#print axioms Match.token_count
#print axioms Match.sift_stable
#print axioms Prunes.fixed_unique
#print axioms Prunes.survive
#print axioms Guards.enumerate
#print axioms Represents.allowed
#print axioms Numbering.screens
#print axioms isomorphic_rows
#print axioms representative
#print axioms masks_of_nine
#print axioms maskCoverage_of_diamond
#print axioms Certificate.of_tables
#print axioms Certificate.raw_member
#print axioms Certificate.member
#print axioms survival_of_certificate
end Erdos151.Order67.R13
