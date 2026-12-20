import order67_lean.hall27.LocalHall
import order67_lean.hall27.Maximal
import order67_lean.hall27.EightNarrow

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

example : TripleBound → NoEightMasks → NoFourBases → ∀ G : Host, Exterior41.Hall27 G :=
  hall27

example (d : TripleBound) (m : NoEightMasks) (q : NoFourBases) (G : Host) :
    ∀ S, Local27 G S → 125 ≤ edges (inherited G S) →
      269 * (markedPairs G S - 216) + 257 * barePairs G S + 185 * shortfall G S ≤ 10623 :=
  hall27 d m q G

example {G : Host} {S : Set67} (d : TripleBound) (m : NoEightMasks) (q : NoFourBases)
    (h : Local27 G S) (many : 125 ≤ edges (inherited G S)) :
    269*(2*edges (inherited G S)-216) + 514*bareEdges G S + 185*shortfall G S ≤ 10623 ∧
    bareEdges G S ≤ 2 ∧ barePairs G S ≤ 4 ∧ mass G (complement S) S ≤ 101 :=
  ⟨(unordered_iff G S).mp (hall27 d m q G S h many), consequences (hall27 d m q G) h many⟩

-- The general allowance at sixteen positions is all that is needed.
example : PrivateCaps 8 16 40 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
example : ¬ PrivateCaps 8 17 22 := fun h => by have := (h.eight rfl).2 rfl; omega
example : ¬ PrivateCaps 10 7 31 := fun h => by have := (h.ten rfl).2.2.1 rfl; omega
example : floorAt 13 = 1284 ∧ price 13 = 0 := by decide
example : 5 * (price 10 + price 9 - 30) = 60 + pay5 10 9 + 15 ∧
    ¬ 5 * (price 10 + price 9 - 30) ≤ 60 + pay5 10 9 + 14 := by decide
example : 5 * (price 9 + price 10 - 30) = pay5 9 10 + pay5 10 9 := by decide
example : (27 : Int) * 349 + 40 * 30 = 10623 ∧ (2 : Int)*269-24 = 514 := by decide
example : (269 : Int)*34 + 514*3 = 10688 ∧ (10623 : Int) < 10688 := by decide
-- With three unordered edges, incorrectly using 257 permits a forbidden row.
example : (269 : Int)*34 + 257*3 ≤ 10623 ∧ ¬ (269 : Int)*34 + 257*6 ≤ 10623 := by decide
-- With four ordered incidences, incorrectly using 514 excludes a passing row.
example : (269 : Int)*34 + 257*4 ≤ 10623 ∧ ¬ (269 : Int)*34 + 514*4 ≤ 10623 := by decide
example : (351 : Int)-2*125 = 101 ∧ ¬ (351 : Int)-2*125 ≤ 100 := by decide

example : Exceptional 10 6 34 34 0 0 34 ∧ ¬ Exceptional 10 6 34 34 0 1 33 := by
  unfold Exceptional
  decide
example : Exceptional 8 17 24 24 1 2 22 ∧ ¬ Exceptional 8 16 24 24 0 0 24 := by
  unfold Exceptional
  decide

-- Only this final demonstration consumes the independent histogram.
theorem ceiling {G : Host} {S : Set67} (d : TripleBound) (m : NoEightMasks)
    (q : NoFourBases) (h : Local27 G S) (hist : Exterior41.Histogram27 G) :
    edges (inherited G S) ≤ 124 :=
  induced124 h (hall27 d m q G) hist

#print axioms degree_range
#print axioms L_safe
#print axioms forty
#print axioms make_groups
#print axioms floor_values
#print axioms floor_bound
#print axioms private_floor
#print axioms alpha_five
#print axioms density76
#print axioms narrow_star
#print axioms Eight.Trial.root
#print axioms star_bound
#print axioms eight_charge
#print axioms nine_cap
#print axioms ten_eight
#print axioms ten_seven
#print axioms noFourMinimal_of_bases
#print axioms six_bound
#print axioms eleven_cap
#print axioms table
#print axioms marked_promotion
#print axioms pay5_exact
#print axioms credit_budget
#print axioms pair_bound
#print axioms sorted_prefix
#print axioms prefix_loss
#print axioms ordinary
#print axioms column_bound
#print axioms contact_transpose
#print axioms root_price
#print axioms degree_excess
#print axioms hall_of_floors
#print axioms local_bound
#print axioms hall27
#print axioms unordered_iff
#print axioms consequences
#print axioms caps_or_exception
#print axioms failed_floor
#print axioms failed_cut
#print axioms insert_cap
#print axioms failed_maximal
#print axioms hall_of_maximal_singles
#print axioms ceiling

end Erdos151.Order67.LocalHall
