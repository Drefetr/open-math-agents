import Order67G11BandPoint
import Order67G11PairLoss

/-! Any of the bounded weights costs at most one per high vertex
and at most thirteen additional units per bare degree above ten. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph G12
open scoped Classical

variable (G : SimpleGraph (Fin 67))

theorem total_le_of_max (k : Pair.Shape) (a : Nat) (top : ∀ v, k.weight (bareDegree G v) ≤ 1 + a) :
    Pair.total G k ≤ highCount G + a * (Band.heavySet G).card := by
  have low : ∀ i : Fin 11, k.weight i.val ≤ 1 := by cases k <;> decide +kernel
  have localBound (v) (_ : v ∈ highSet G) :
      k.weight (bareDegree G v) ≤ 1 + (if v ∈ Band.heavySet G then a else 0) := by
    split
    · exact top v
    next out =>
      have h : bareDegree G v < 11 :=
        Nat.lt_of_not_ge (fun he => out (mem_filter.mpr ⟨mem_univ _,he⟩))
      exact low ⟨_,h⟩
  have sum := sum_le_sum localBound
  have cnt : (highSet G).card = highCount G := rfl
  have num := card_le_card (show (highSet G).filter (· ∈ Band.heavySet G) ⊆
    Band.heavySet G from fun _ h => (mem_filter.mp h).2)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at sum
  unfold Pair.total
  rw [Nat.mul_comm _ a] at sum
  have := Nat.mul_le_mul_left a num
  omega

theorem total_le (k : Pair.Shape) (top : ∀ v, k.weight (bareDegree G v) ≤ 14) :
    Pair.total G k ≤ highCount G + 13 * (Band.heavySet G).card :=
  total_le_of_max G k 13 top

#print axioms total_le_of_max
#print axioms total_le
end Erdos151.Order67.G11.Frontier
