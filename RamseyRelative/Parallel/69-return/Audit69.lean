import TripleBudget
import Thirteen

/-! Specialize the main conclusions to the fifteen-site construction. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)

variable {α : Type} {d : Enumeration α} {G H Q : α → α → Prop}
  {D F X I : α → Prop} {C q : Nat}

private theorem step69 (q : Nat) (hq : 3 ≤ q) : M q + 13 ≤ M (q+3) :=
  thirteen_gap (q := q) hq

theorem return_three_bound
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X) :
    d.card allV + 10 ≤ M C + d.card X :=
  return_three_bound_of_gap step69 g s cap hC roots size part cov

theorem return_three
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X) (cost : d.card X ≤ 10) :
    Realized C (d.card allV) :=
  return_three_of_gap step69 g s cap hC roots size part cov cost

theorem return_eleven
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C) (hC : 6 ≤ C)
    (roots : Independent G D) (size : d.card D = 3)
    (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X)
    (cost : d.card X = 11) (order : d.card allV = M C + 1) :
    M C = M (C-3) + 13 ∧ d.card (fun z => F z ∧ ¬ X z) = M (C-3) :=
  return_eleven_of_gap step69 g s cap hC roots size part cov cost order

theorem iterated_thirteen
    (hq : 3 ≤ q) (j : Nat) : M q + 4*j + j/3 ≤ M (q+j) :=
  iterated_thirteen_of_gap step69 hq j

theorem independent_cubic_bound
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C)
    (sub : Inside I (cubic d Q)) (ind : Independent Q I) : d.card I ≤ 2 :=
  independent_cubic_bound_of_gap step69 h ext hC sub ind

theorem at_most_four_cubic
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C) :
    d.card (cubic d Q) ≤ 4 :=
  at_most_four_cubic_of_gap step69 h ext hC

theorem preceding_hit
    (hC : 8 ≤ C) (step : M C = M (C-1) + 4)
    (h : Good d (C-1) Q) (ext : d.card allV = M (C-1))
    (size : d.card D = 4) (hit : Hits Q d.card (C-1) allV D) :
    Capped Q d.card (C-2) (fun y => ¬ D y) ∧
    d.card (fun y => ¬ D y) = M (C-2) ∧
    M (C-3) + 5 ≤ M (C-2) ∧ M (C-4) + 10 ≤ M (C-2) ∧
    ∀ x, ¬ D x → 4 ≤ d.card (fun y => ¬ D y ∧ Q x y) :=
  preceding_hit_of_gap step69 hC step h ext size hit

#print RootCover
#print tripleBudget

-- ReturnThree
#check return_safe
#print axioms return_safe
#check return_cap
#print axioms return_cap
#check return_restriction
#print axioms return_restriction
#check return_three_bound_of_gap
#print axioms return_three_bound_of_gap
#check return_three_of_gap
#print axioms return_three_of_gap
#check return_eleven_of_gap
#print axioms return_eleven_of_gap

-- TripleBudget
#check iterated_thirteen_of_gap
#print axioms iterated_thirteen_of_gap
#check two_block_triples
#print axioms two_block_triples
#check triple_budget_gap
#print axioms triple_budget_gap
#check triple_repair
#print axioms triple_repair
#check return_budget
#print axioms return_budget
#check triple_closed
#print axioms triple_closed
#check closed_three
#print axioms closed_three
#check degree_sum_three
#print axioms degree_sum_three
#check independent_cubic_bound_of_gap
#print axioms independent_cubic_bound_of_gap
#check cubic_row_bound
#print axioms cubic_row_bound
#check at_most_four_cubic_of_gap
#print axioms at_most_four_cubic_of_gap
#check preceding_hit_of_gap
#print axioms preceding_hit_of_gap
#check preceding_incidence
#print axioms preceding_incidence
#check preceding_cubics
#print axioms preceding_cubics

-- Specializations
#check return_three_bound
#print axioms return_three_bound
#check return_three
#print axioms return_three
#check return_eleven
#print axioms return_eleven
#check iterated_thirteen
#print axioms iterated_thirteen
#check independent_cubic_bound
#print axioms independent_cubic_bound
#check at_most_four_cubic
#print axioms at_most_four_cubic
#check preceding_hit
#print axioms preceding_hit

end Erdos151.RamseyRelative.Gap
