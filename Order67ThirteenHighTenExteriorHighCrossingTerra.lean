import Order67ThirteenHighTenJointDegreeRefinement

/-! Pointwise selected-high bare crossings to an eight-row and its missed high. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_selected_high_crossing {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {z w : Fin 67}
    (hP : P ⊆ H) (hA : H \ P = insert w K) (hKJ : K ⊆ J)
    (hInd : G.IsIndepSet (↑J : Set (Fin 67))) (hz : z ∈ K) :
    bareContacts G H z ≤ bareContacts G P z + (if Bare G z w then 1 else 0) := by
  let R := H.filter (Bare G z)
  let T := P.filter (Bare G z)
  have hwP : w∉P := by
    have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
    exact (mem_sdiff.mp hwA).2
  have hSub : R ⊆ insert w T := by
    intro u hu
    obtain ⟨huH,huB⟩ := mem_filter.mp hu
    by_cases huP : u∈P
    · exact mem_insert_of_mem (mem_filter.mpr ⟨huP,huB⟩)
    · have huA : u∈H \ P := mem_sdiff.mpr ⟨huH,huP⟩
      rw [hA] at huA
      rcases mem_insert.mp huA with rfl | huK
      · exact mem_insert_self _ _
      · exact False.elim (hInd (hKJ hz) (hKJ huK) huB.1.ne huB.1)
  by_cases hw : Bare G z w
  · have hCard := card_le_card hSub
    have hwT : w∉T := fun h => hwP (mem_filter.mp h).1
    rw [card_insert_of_notMem hwT] at hCard
    simp only [if_pos hw]
    change R.card ≤ T.card+1
    omega
  · have hSub' : R ⊆ T := by
      intro u hu
      rcases mem_insert.mp (hSub hu) with h | h
      · subst u
        exact False.elim (hw (mem_filter.mp hu).2)
      · exact h
    have hCard := card_le_card hSub'
    simp only [if_neg hw,add_zero]
    exact hCard

#print axioms eight_exterior_selected_high_crossing
end Erdos151.Order67.RankTenJoint
