import order67_lean.floor125.Floor125

namespace Erdos151.Order67.Floor125
open Reduction Exterior41

example {G : Host} (host : HostInput G) (early : Enumeration false) (late : Enumeration true) :
    K4Free G → Cap G → (∀ v, degree G v ≤ 13) → 33 ≤ highCount G → highCount G ≤ 43 →
    ∀ Q, Witness G Q → order Q = 27 → 125 ≤ edges Q :=
  floor125 host early late

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (diam : Complete G)
    (h : 33 ≤ highCount G) (host : HostInput G) (early : Enumeration false)
    (late : Enumeration true) (hall : Hall27 G) (hist : Histogram27 G)
    (w : Witness G Q) (n : order Q = 27) : False :=
  exclude h4 cap diam h host early late hall hist w n

example {Q : Host} (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (f : Failure65 Q) (e : Enumeration false) : 124 ≤ edges Q :=
  floor124 k m n caps f e

example {Q : Host} (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (s : Screens true Q) (e : Enumeration true)
    (eq : edges Q = 124) (t : edges Q < triangles Q) : False :=
  strict124 k m n caps s e eq t

example : (2*124 - 8*27 : Int) = 32 := by decide
example : ¬ (125 : Int) ≤ 123 := (branch_split 123).mpr (.inl (by decide))
example : ¬ (125 : Int) ≤ 124 := (branch_split 124).mpr (.inr rfl)
example : ¬ ((125 : Int) ≤ 123 ∨ (125 : Int) = 124) := by decide
example : Applies .strict 124 125 10 := by unfold Applies; decide
example : ¬ Applies .strict 124 124 8 := by unfold Applies; decide
example : ¬ Applies .many 124 124 8 := by unfold Applies; decide
example : ¬ Applies .few 124 124 12 := by unfold Applies; decide
example : ¬ (Applies .strict 124 124 8 ∨ Applies .many 124 124 8) := by
  simp [Applies]
example : ¬ (Applies .strict 124 124 12 ∨ Applies .few 124 124 12) := by
  simp [Applies]
example : (∀ l, 9 ≤ l → l ≤ 11 → ¬ (l ≤ 8 ∨ 12 ≤ l)) := by omega

example : twelve14.length = 84 ∧ twelve15.length = 141 := by decide +kernel

/-- Negating the excess price on a real row falsifies its upper bound. -/
theorem sign_mutation :
    let p := coeff .strict
    let r := [200,200,200,200,200,200,400,400,104860841,104860841,104860841,104860841]
    twelve15.head? = some r ∧ rowScore .strict (schedule .strict) 12 r ≤ -100 ∧
    0 < scalar {p with b := -p.b} 12 (linkOf r) (netOf (schedule .strict) 12 r) := by
  decide +kernel

#print axioms sum_scores
#print axioms localScore_inactive
#print axioms localScore_eq
#print axioms eliminate
#print axioms listed_triangle
#print axioms assignment
#print axioms nodup_triangles
#print axioms Paired.row
#print axioms Paired.unique
#print axioms Paired.owner
#print axioms no_alternation
#print axioms no_even_cycle
#print axioms odd_cycles
#print axioms bare_group_bound
#print axioms degree12
#print axioms twelve_excess
#print axioms caps40_of_table
#print axioms exterior40
#print axioms caps40
#print axioms prescribe_size_of_bound
#print axioms prescribe_size40
#print axioms sign_mutation
#print axioms adjacent_starts
#print axioms deficient
#print axioms cap16
#print axioms partial_test
#print axioms initial_survival
#print axioms realised
#print axioms certified
#print axioms impossible
#print axioms floor124
#print axioms strict124
#print axioms equal124
#print axioms branch_split
#print axioms individual
#print axioms floor125
#print axioms exclude
#print axioms Strong.mono
#print axioms remainder_exists
#print axioms losses_closed
#print axioms Remainder.closed
#print axioms Remainder.centre_out
#print axioms Remainder.link_out
#print axioms erase_cost
#print axioms cost_eq
#print axioms Remainder.budget
#print axioms Remainder.start_cost
#print axioms Remainder.survives
#print axioms request_offered
#print axioms in_subsets
#print axioms subsets_nodup
#print axioms subsets_length
#print axioms choices_nodup
#print axioms choices_symm
#print axioms reciprocal
#print axioms Remainder.common_bad
#print axioms codegree
#print axioms ticket_digits
#print axioms changed_common_subset
#print axioms twoLight
#print axioms label_swap
#print axioms in_tickets
#print axioms survives
#print axioms rates_ok
#print axioms tickets_sum
#print axioms link_eq
#print axioms net_eq
#print axioms check_limits
#print axioms check_twelve
#print axioms twelve_bound
#print axioms projected_bound
#print axioms small_label
#print axioms label_digits
#print axioms ticket_roundtrip
#print axioms row_roundtrip
#print axioms mask_weight
#print axioms label_tests
#print axioms Remainder.passes
#print axioms preliminary
#print axioms crossing_eq
#print axioms Passes.weaker
#print axioms start_of_light
#print axioms Preliminary.no_residual
#print axioms Before.sound
#print axioms Before.start
#print axioms Before.stop
#print axioms survives_intersection
#print axioms Preliminary.clears
#print axioms Passes.accepted
#print axioms Preliminary.all_masks
#print axioms exact_excess
#print axioms positive
#print axioms cumulative_mono
#print axioms opposite
#print axioms rem_size
#print axioms rem_degree
#print axioms rem_positive
#print axioms minus_edges
#print axioms missed_restores
#print axioms four_partition
#print axioms restore_spokes
#print axioms small_restores
#print axioms exists_nbr
#print axioms fourth
#print axioms remainder_pair
#print axioms remainder67
#print axioms remainder_bound
#print axioms rem_edges
#print axioms screens
#print axioms Switch.ring_length
#print axioms Switch.groups_le
#print axioms Switch.row_eq
#print axioms Switch.reverse_total
#print axioms Switch.drops_le_gains
#print axioms Switch.tree_size
#print axioms Switch.distinct_sizes
#print axioms Switch.gains_at
#print axioms Switch.edge_charge
#print axioms Switch.charges
#print axioms Switch.budget
#print axioms Switch.gap
#print axioms light_gap
end Erdos151.Order67.Floor125
