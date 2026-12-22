import Order67ThirteenHighTenSelectedColumnOverloadTerra
import Order67ThirteenHighTenExteriorHighCrossingTerra

/-! Physical selected-terminal form of the grade-ten column overload. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_selected_grade_ten_column {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {z w : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hP : P ⊆ H) (hA : H \ P=insert w K) (hKJ : K ⊆ J)
    (hJind : G.IsIndepSet (↑J : Set (Fin 67)))
    (hzK : z∈K) (hz10 : bareDegree G z=10)
    (hGrade : ∀ u∈P, bareDegree G u≤9)
    (hNine : (P.filter fun u => bareDegree G u=9).card≤2) :
    19 ≤ 3*bareContacts G P z + 5*(if Bare G z w then 1 else 0) := by
  have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
  have hwH : w∈H := (mem_sdiff.mp hwA).1
  have hwP : w∉P := (mem_sdiff.mp hwA).2
  have hOutside (u : Fin 67) (huH : u∈H) (huB : Bare G z u) : u∈P ∨ u=w := by
    by_cases huP : u∈P
    · exact Or.inl huP
    · have huA : u∈H \ P := mem_sdiff.mpr ⟨huH,huP⟩
      rw [hA] at huA
      rcases mem_insert.mp huA with hu | huK
      · exact Or.inr hu
      · exact False.elim (hJind (hKJ hzK) (hKJ huK) huB.1.ne huB.1)
  have hOver := grade_ten_selected_column_overload ctx ha hz10 hP hwH hwP hOutside hGrade
  omega

#print axioms eight_exterior_selected_grade_ten_column
end Erdos151.Order67.RankTenJoint
