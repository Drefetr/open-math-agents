import Order67ThirteenHighTenGradeNineThinNeighboursTerra

/-! A thin grade-nine high cannot be supported entirely on grade-at-most-nine P. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem grade_nine_two_row_neighbours_impossible {G : SimpleGraph (Fin 67)}
    {H P : Finset (Fin 67)} {z : Fin 67} (ctx : ManyHigh.Context G H)
    (ha : G.indepNum=10) (hzH : z∈H) (hz9 : bareDegree G z=9)
    (hP : P ⊆ H) (hGrade : ∀ u∈P,bareDegree G u≤9)
    (hOutside : ∀ u∈H, Bare G z u → u∈P)
    (hTwo : bareContacts G P z=2) : False := by
  let R := H.filter (Bare G z)
  let T := P.filter (Bare G z)
  have hEq : R=T := by
    ext u
    constructor
    · intro hu
      obtain ⟨huH,huB⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hOutside u huH huB,huB⟩
    · intro hu
      obtain ⟨huP,huB⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hP huP,huB⟩
  have hRc : R.card=2 := by rw [hEq]; exact hTwo
  have hThin : bareContacts G H z≤2 := by change R.card≤2; omega
  have hPair := (grade_nine_thin_high_neighbours_large ctx ha hzH hz9 hThin).2
  obtain ⟨a,b,hab,hSet⟩ := card_eq_two.mp hRc
  have haR : a∈R := by rw [hSet]; simp
  have hbR : b∈R := by rw [hSet]; simp
  have haP : a∈P := (mem_filter.mp (hEq ▸ haR)).1
  have hbP : b∈P := (mem_filter.mp (hEq ▸ hbR)).1
  have hsum := hPair a haR b hbR hab
  have ha9 := hGrade a haP
  have hb9 := hGrade b hbP
  omega

#print axioms grade_nine_two_row_neighbours_impossible
end Erdos151.Order67.RankTenJoint
