import Order67G11LiveEight
import Order67G11FlagPoint
import Order67G11TwentyFiveSpec

/-! Only marked neighbours outside the live set require the supplement.
The internal excess therefore saves at least eight times the common
lower bound on supplements when the live set is nonempty. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (A : Finset (Fin 67))

theorem inside_eq (v : Fin 67) :
    insideMarked G A v = (markedNbrs G v ∩ A).card := by
  unfold insideMarked
  congr 1
  ext y
  simp only [markedNbrs,mem_filter,mem_univ,true_and,mem_inter]
  exact and_comm

noncomputable def surplus (v : Fin 67) : Nat :=
  if v ∈ A then (markedNbrs G v ∩ A).card - 8 else 0

theorem surplus_live (ne : (live G univ).Nonempty) :
    8 ≤ ∑ v, surplus G (live G univ) v := by
  simp only [surplus,← sum_filter,filter_mem_eq_inter,univ_inter,← inside_eq]
  exact (live_minimum_eight ne).2

theorem supplement_le (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin 67) (l a : Nat) (ha : flag A v = true → a ≤ l) :
    (∑ y ∈ markedNbrs G v, if flag A v && !flag A y then l else 0) + a * surplus G A v ≤
      if flag A v then (G.degree v - bareDegree G v - 8) * l else 0 := by
  by_cases hv : v ∈ A
  · have onV : flag A v = true := by simp [flag,hv]
    have e (y : Fin 67) : (flag A v && !flag A y) = true ↔ y ∉ A := by simp [flag,hv]
    simp_rw [e]
    rw [onV,if_pos rfl,← sum_filter,sum_const,smul_eq_mul]
    have cut : (markedNbrs G v).filter (fun y => y ∉ A) = markedNbrs G v \ A := by
      ext
      simp
    rw [cut,card_sdiff,original_partition,Nat.add_sub_cancel_left,inter_comm A]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ha onV)) _).trans ?_
    rw [surplus,if_pos hv,mul_comm l,← add_mul]
    apply Nat.mul_le_mul_right
    have lo := hA v hv
    have hi : (markedNbrs G v ∩ A).card ≤ (markedNbrs G v).card := card_le_card inter_subset_left
    omega
  · simp [surplus,flag,hv]

#print axioms supplement_le
end Erdos151.Order67.G11.TwentyFive
