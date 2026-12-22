import order67_lean.selection32.Negative

/-! Check the interfaces from a separate module. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

variable {G : Host} {row : PriceCase} {i0 : Nat}

example (k : K4Free G) (cap : Cap G)
    (room : count (inactive G) ≤ i0) (sm : count (inactive G) ≤ 8) :
    ∃ r c, Selection G (uniformSaving G i0) r c :=
  uniform_selection k cap room sm

example (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (lo : 27 ≤ supportSize G) (hi : supportSize G ≤ 28)
    (fees : Charges12) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (e : exc (J G) = 18) (five : 1 ≤ count (fives G)) (top : count (fives G) ≤ 9)
    (bound : deficit G - exc (J G) ≤ 7) :
    87*1336 + bareCost G + 174*(if deficit G - 18 < 5 then 1 else 0) ≤
      87*W G - 58*M G + 14*MHH G + 3*546 + profile G (j G) - uniformSaving G 11 :=
  price33 k cap h32 lo hi fees span e five top bound

example (k : K4Free G) (cap : Cap G) (h32 : highCount G = 32)
    (lo : 27 ≤ supportSize G) (fees : Charges12)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (bound : deficit G - exc (J G) ≤ 7) (hit : Matches G row) :
    PriceInequality G row (rowSaving G row) :=
  matched_price k cap h32 lo fees span bound hit

example {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (floor27 : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G)) (upper : exc (J G) ≤ 20)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7)
    (fees : Charges12) :
    ∃ row, Matches G row ∧ PriceInequality G row (rowSaving G row) :=
  necessary k cap bad h32 floor27 rank density upper span five bound fees

example {G : Host} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (b : Boundary G) (nine : ComparisonFloors.Nine) (ten : ComparisonFloors.Ten) :
    ∃ row, Matches G row ∧ Columns.target row ≤ Columns.sum G row ∧
      ∀ group : Set67,
        total (fun v => keep (group v ∧ outside G v) ((j G v - Z G (35-row.bot) v : Nat) : Int)) ≤
        total (fun v => keep (group v ∧ outside G v) (into (marked G) (highs G) v)) :=
  price_columns k cap bad h32 b (charges12 nine ten)

#print axioms deletions_of_span
#print axioms seven_full
#print axioms seven_isolated
#print axioms put_good
#print axioms put_needed
#print axioms regular_step
#print axioms Link.balanced
#print axioms seven_extension
#print axioms Link.templates
#print axioms Link.star_masks
#print axioms covering_extension
#print axioms four_start
#print axioms Small.shade
#print axioms four_eight
#print axioms xor_seven
#print axioms inactive_start
#print axioms fixed_order
#print axioms run_order
#print axioms hh_count
#print axioms size_count
#print axioms uniform_order
#print axioms uniform_saved
#print axioms uniform_selection
#print axioms expensive
#print axioms four_nine
#print axioms ten_pivot
#print axioms four_ten
#print axioms expensive_selection
#print axioms top_selection
#print axioms top_price
#print axioms Z_exact
#print axioms hinc
#print axioms local_charge
#print axioms high_charge
#print axioms charges12
#print axioms validReduced12
#print axioms validReduced13
#print axioms reducedCharges12
#print axioms restoration_checks
#print axioms fee_checks
#print axioms comparison66
#print axioms full_active_excess
#print axioms deficit_balance
#print axioms crossing_bounds
#print axioms natural_cost
#print axioms retained_iff
#print axioms domain_cover
#print axioms tuple_counts
#print axioms overlap_count
#print axioms overlap36
#print axioms row_unique
#print axioms witness_missing33
#print axioms graph_domain
#print axioms assignCase
#print axioms Conflict.parity
#print axioms Conflict.bip_pair
#print axioms Conflict.odd_pair
#print axioms Conflict.stable_budget
#print axioms plain_pairs
#print axioms plain
#print axioms eight_width64
#print axioms eight_no_split
#print axioms eight_edges
#print axioms Six.active_roots
#print axioms restored_mass
#print axioms Outer.pair_slack
#print axioms slack_of_roots
#print axioms slack_extension
#print axioms mode_extension
#print axioms comparison_bound
#print axioms selection_score
#print axioms Selection.score
#print axioms selection_row
#print axioms matched_price
#print axioms price33
#print axioms Columns.objective_iff
#print axioms Columns.objective
#print axioms necessary
#print axioms price_columns
#print axioms exclude_of_prices
#print axioms reject_later
#print axioms reject_active
#print axioms reject_chord
#print axioms price_values

end Erdos151.Order67.Selection32
