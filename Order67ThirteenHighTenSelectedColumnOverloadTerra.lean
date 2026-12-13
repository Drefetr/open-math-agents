import Order67ThirteenHighTenGradeTenHighGradeSumTerra

/-! Grade-ten selected highs require large bare columns into a bounded-grade row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade_ten_selected_column_overload {G : SimpleGraph (Fin 67)}
    {H P : Finset (Fin 67)} {z w : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hz10 : bareDegree G z=10) (hP : P ⊆ H) (hwH : w∈H) (hwP : w∉P)
    (hOutside : ∀ u∈H, Bare G z u → u∈P ∨ u=w)
    (hGrade : ∀ u∈P, bareDegree G u≤9) :
    21 ≤ 3*bareContacts G P z + 5*(if Bare G z w then 1 else 0) +
      (P.filter fun u => bareDegree G u=9).card := by
  let R := H.filter (Bare G z)
  let T := P.filter (Bare G z)
  let Q := P.filter fun u => bareDegree G u=9
  have hTsub : T ⊆ P := filter_subset _ _
  have hwT : w∉T := fun h => hwP (mem_filter.mp h).1
  have hEach (u : Fin 67) (hu : u∈T) : bareDegree G u ≤
      8+(if bareDegree G u=9 then 1 else 0) := by
    have hMax := hGrade u (hTsub hu)
    split <;> omega
  have hTsum := sum_le_sum hEach
  have hN : (∑ u∈T, if bareDegree G u=9 then 1 else 0) ≤ Q.card := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro u hu
    obtain ⟨huT,hu9⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hTsub huT,hu9⟩
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hTsum
  have hFloor := grade_ten_bare_high_grade_sum ctx ha hz10
  change 5*R.card+21 ≤ ∑ u∈R,bareDegree G u at hFloor
  have hTcard : T.card=bareContacts G P z := rfl
  have hwMax := (bare_degree_le_independence_number G w).trans_eq ha
  change 21 ≤ 3*T.card+5*(if Bare G z w then 1 else 0)+Q.card
  by_cases hw : Bare G z w
  · have hEq : R=insert w T := by
      ext u
      constructor
      · intro hu
        obtain ⟨huH,huB⟩ := mem_filter.mp hu
        rcases hOutside u huH huB with huP | rfl
        · exact mem_insert_of_mem (mem_filter.mpr ⟨huP,huB⟩)
        · exact mem_insert_self _ _
      · intro hu
        rcases mem_insert.mp hu with rfl | huT
        · exact mem_filter.mpr ⟨hwH,hw⟩
        · obtain ⟨huP,huB⟩ := mem_filter.mp huT
          exact mem_filter.mpr ⟨hP huP,huB⟩
    rw [hEq,card_insert_of_notMem hwT,sum_insert hwT] at hFloor
    simp only [if_pos hw]
    omega
  · have hEq : R=T := by
      ext u
      constructor
      · intro hu
        obtain ⟨huH,huB⟩ := mem_filter.mp hu
        rcases hOutside u huH huB with huP | rfl
        · exact mem_filter.mpr ⟨huP,huB⟩
        · exact False.elim (hw huB)
      · intro hu
        obtain ⟨huP,huB⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hP huP,huB⟩
    rw [hEq] at hFloor
    simp only [if_neg hw,mul_zero,add_zero]
    omega

#print axioms grade_ten_selected_column_overload
end Erdos151.Order67.RankTenJoint
