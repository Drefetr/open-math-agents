import Order67ThirteenHighTenEightExcessProbe

/-! Grade accounting on four genuinely selected highs. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_terminal_selected_high_grades {G : SimpleGraph (Fin 67)}
    {H J : Finset (Fin 67)} {x : Fin 67}
    (ha : G.indepNum = 10) (hx : x ∈ J ∩ H)
    (hx10 : bareDegree G x = 10) (hWidth : (J ∩ H).card = 4) :
    let S := (J ∩ H).erase x
    let m := (S.filter fun z => bareDegree G z = 10).card
    let j := (S.filter fun z => bareDegree G z = 9).card
    m+j ≤ 3 ∧ (∑ z ∈ J ∩ H, bareDegree G z) ≤ 34+2*m+j := by
  intro S m j
  have hSc : S.card = 3 := by
    change ((J ∩ H).erase x).card = 3
    rw [card_erase_of_mem hx,hWidth]
  have hDis : Disjoint (S.filter fun z => bareDegree G z = 10)
      (S.filter fun z => bareDegree G z = 9) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have h10 := (mem_filter.mp hz).2
    have h9 := (mem_filter.mp hz').2
    omega
  have hCards := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    (S.filter fun z => bareDegree G z=10) ∪ (S.filter fun z => bareDegree G z=9) ⊆ S)
  rw [card_union_of_disjoint hDis] at hCards
  have hT : (∑ z ∈ S, if bareDegree G z=10 then 2 else 0) = 2*m := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    omega
  have hN : (∑ z ∈ S, if bareDegree G z=9 then 1 else 0) = j := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hEach (z : Fin 67) (_ : z ∈ S) : bareDegree G z ≤
      8 + (if bareDegree G z=10 then 2 else 0) + (if bareDegree G z=9 then 1 else 0) := by
    have hMax := (bare_degree_le_independence_number G z).trans_eq ha
    split <;> split <;> omega
  have hs := sum_le_sum hEach
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hSc,hT,hN] at hs
  have hSet : insert x S = J ∩ H := by
    change insert x ((J ∩ H).erase x) = J ∩ H
    exact insert_erase hx
  have hxS : x ∉ S := by simp [S]
  have hScore : (∑ z ∈ J ∩ H, bareDegree G z) =
      bareDegree G x + ∑ z ∈ S, bareDegree G z := by
    rw [← hSet,sum_insert hxS]
  exact ⟨by omega, by rw [hScore,hx10]; omega⟩

#print axioms eight_terminal_selected_high_grades
end Erdos151.Order67.RankTenJoint
