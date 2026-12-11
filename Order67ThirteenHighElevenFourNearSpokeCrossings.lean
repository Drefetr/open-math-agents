import Order67BarePacking

/-! The six omitted highs saturate a twelve-incidence capacity. -/

namespace Erdos151.Order67

open Finset SimpleGraph

theorem rank_eleven_four_exact_crossings_of_capacity
    {G : SimpleGraph (Fin 67)} {S T : Finset (Fin 67)}
    (hCard : T.card = 6)
    (hLower : ∀ x ∈ T, 2 ≤ bareContacts G S x)
    (hCapacity : (∑ x ∈ T, bareContacts G S x) ≤ 12) :
    ∀ x ∈ T, bareContacts G S x = 2 := by
  have hConst : (∑ x ∈ T, (2 : ℕ)) = 12 := by
    simp [hCard]
  have hSumEq : (∑ x ∈ T, (2 : ℕ)) = ∑ x ∈ T, bareContacts G S x := by
    apply le_antisymm
    · exact sum_le_sum (fun x hx => hLower x hx)
    · exact hCapacity.trans_eq hConst.symm
  have hPoint := (sum_eq_sum_iff_of_le (fun x hx => hLower x hx)).mp hSumEq
  intro x hx
  exact (hPoint x hx).symm

#print axioms rank_eleven_four_exact_crossings_of_capacity

end Erdos151.Order67
