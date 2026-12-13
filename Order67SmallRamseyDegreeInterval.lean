import Order67OrdinaryMissedSetRecursion

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem residual_cap_one_any_three (s : Nat) : ResidualOrderCap 1 s 3 := by
  apply residual_order_cap_of_first_exclusion
  intro F hF ha _
  apply hF (univ : Finset (Fin 4))
  refine ⟨?_,by decide⟩
  intro i _ j _ hne
  by_contra h
  have hind : F.IsIndepSet (↑({i,j} : Finset (Fin 4)) : Set _) := by
    intro x hx y hy hxy hadj
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact h hadj
    · exact h hadj.symm
    · exact hxy rfl
  have hle := hind.card_le_indepNum.trans ha
  simp [hne] at hle

theorem residual_cap_two_three_six : ResidualOrderCap 2 3 6 :=
  residual_order_cap_odd_step (residual_cap_one_any_three 2) (by decide)

theorem residual_three_four_ten_degree {F : SimpleGraph (Fin 10)} (hF : F.CliqueFree 4)
    (ha : F.indepNum≤3) (hs : ∀ T, Safe F T → T.card≤4) (v : Fin 10) :
    3≤F.degree v ∧ F.degree v≤4 := by
  have h := residual_order_degree_interval residual_cap_two_three_six hF ha hs v
  omega

#print axioms residual_cap_one_any_three
#print axioms residual_cap_two_three_six
#print axioms residual_three_four_ten_degree
end Erdos151.Order67
