import Order67ThirteenHighTenGradeNineTwoRowTerra

/-! A selected grade-nine high cannot have exactly two row contacts and miss w. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_selected_grade_nine_column {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {z w : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hP : P ⊆ H) (hA : H \ P=insert w K) (hKJ : K ⊆ J) (hKH : K ⊆ H)
    (hJind : G.IsIndepSet (↑J : Set (Fin 67)))
    (hzK : z∈K) (hz9 : bareDegree G z=9)
    (hGrade : ∀ u∈P,bareDegree G u≤9) (hNo : ¬Bare G z w) :
    bareContacts G P z≠2 := by
  intro hTwo
  have hOutside (u : Fin 67) (huH : u∈H) (huB : Bare G z u) : u∈P := by
    by_contra huP
    have huA : u∈H \ P := mem_sdiff.mpr ⟨huH,huP⟩
    rw [hA] at huA
    rcases mem_insert.mp huA with rfl | huK
    · exact hNo huB
    · exact hJind (hKJ hzK) (hKJ huK) huB.1.ne huB.1
  exact grade_nine_two_row_neighbours_impossible ctx ha (hKH hzK) hz9 hP hGrade hOutside hTwo

#print axioms eight_exterior_selected_grade_nine_column
end Erdos151.Order67.RankTenJoint
