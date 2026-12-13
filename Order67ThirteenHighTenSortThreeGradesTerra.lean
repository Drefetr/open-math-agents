import Order67ThirteenHighTenExteriorGradeIncidenceTerra

/-! Order the three selected exterior highs by their actual grades. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem three_vertices_sort_by_grade (S : Finset (Fin 67)) (hS : S.card=3)
    (g : Fin 67 → Nat) :
    ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ S={a,b,c} ∧ g a≤g b ∧ g b≤g c := by
  obtain ⟨a,b,c,hab,hac,hbc,hSet⟩ := card_eq_three.mp hS
  by_cases hAB : g a≤g b
  · by_cases hBC : g b≤g c
    · exact ⟨a,b,c,hab,hac,hbc,hSet,hAB,hBC⟩
    · by_cases hAC : g a≤g c
      · refine ⟨a,c,b,hac,hab,hbc.symm,?_,hAC,by omega⟩
        rw [hSet]; ext z; simp [or_comm,or_left_comm,or_assoc]
      · refine ⟨c,a,b,hac.symm,hbc.symm,hab,?_,by omega,hAB⟩
        rw [hSet]; ext z; simp [or_comm,or_left_comm,or_assoc]
  · by_cases hAC : g a≤g c
    · refine ⟨b,a,c,hab.symm,hbc,hac,?_,by omega,hAC⟩
      rw [hSet]; ext z; simp [or_comm,or_left_comm,or_assoc]
    · by_cases hBC : g b≤g c
      · refine ⟨b,c,a,hbc,hab.symm,hac.symm,?_,hBC,by omega⟩
        rw [hSet]; ext z; simp [or_comm,or_left_comm,or_assoc]
      · refine ⟨c,b,a,hbc.symm,hac.symm,hab.symm,?_,by omega,by omega⟩
        rw [hSet]; ext z; simp [or_comm,or_left_comm,or_assoc]

theorem sorted_three_grade_shapes (a b c : Nat) (ha : a≤10) (hb : b≤10) (hc : c≤10)
    (hab : a≤b) (hbc : b≤c) (hSum : 28≤a+b+c) :
    (a=8 ∧ b=10 ∧ c=10) ∨ (a=9 ∧ b=9 ∧ c=10) ∨
      (a=9 ∧ b=10 ∧ c=10) ∨ (a=10 ∧ b=10 ∧ c=10) := by
  omega

#print axioms three_vertices_sort_by_grade
#print axioms sorted_three_grade_shapes
end Erdos151.Order67.RankTenJoint
