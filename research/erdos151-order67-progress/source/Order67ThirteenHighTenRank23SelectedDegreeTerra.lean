import Order67ThirteenHighTenExteriorIncidenceTerra
import Order67ThirteenHighTenExteriorHighCrossingTerra

/-! Actual selected-high degree sum is controlled by the physical cut columns. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem selected_high_degree_sum_crossing {G : SimpleGraph (Fin 67)}
    {H P K T : Finset (Fin 67)} {x w : Fin 67}
    (hP : P=H.filter (Bare G x)) (hPc : P.card=8) (hInd : G.IsIndepSet P)
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K)
    (hK : K⊆T) (hT : G.IsIndepSet T) :
    8+(∑ z∈K.erase x,bareContacts G H z)+bareContacts G P w ≤
      (∑ q∈P,bareContacts G H q)+bareContacts G K w := by
  have hp : P⊆H := by rw [hP]; exact filter_subset _ _
  have hPoint (z : Fin 67) (hz : z∈K.erase x) :=
    eight_exterior_selected_high_crossing hp hA hK hT (mem_erase.mp hz).2
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib] at hSum
  have hFlag : (∑ z∈K.erase x,if Bare G z w then 1 else 0)≤bareContacts G K w := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp hz).2,RankTwelveCrossing.flipBare hb⟩
  have hCross := eight_exterior_selected_incidence hP hPc hInd hx hw hA
  omega

#print axioms selected_high_degree_sum_crossing
end Erdos151.Order67.RankTenJoint
