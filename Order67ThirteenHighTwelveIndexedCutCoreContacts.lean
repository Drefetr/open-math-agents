import Order67ThirteenHighTwelveMaximumCutLabels
import Order67ThirteenHighTwelveSupportProjection

/-! Contact counts of an indexed cut are row and column bit counts. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

def outsideCutLabel {r w : Nat} (hw : r+w=13) (i : Fin r) : Fin 13 :=
  cutIndex hw (Sum.inl i)

theorem indexedCut_adj_label {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (u v : Fin r ⊕ Fin w) :
    (indexedCut hw B m).Adj (cutIndex hw u) (cutIndex hw v) ↔
      (cutGraph B m).Adj u v := by
  change (cutGraph B m).Adj ((cutIndex hw).symm (cutIndex hw u))
    ((cutIndex hw).symm (cutIndex hw v)) ↔ _
  simp

theorem indexed_cut_core_selected_contacts {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat) (i : Fin r) :
    contacts (indexedCut hw B m) (univ.image (insideLabel hw)) (outsideCutLabel hw i) =
      ((univ : Finset (Fin w)).filter fun j => (m j).testBit i = true).card := by
  symm
  apply card_bij (fun j _ => insideLabel hw j)
  · intro j hj
    have hb := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    exact (indexedCut_adj_label hw B m _ _).mpr hb
  · intro j hj k hk he
    apply Sum.inr.inj
    exact (cutIndex hw).injective he
  · intro z hz
    obtain ⟨hzS,hzAdj⟩ := mem_filter.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hzS
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact (indexedCut_adj_label hw B m _ _).mp hzAdj

#print axioms indexed_cut_core_selected_contacts
end Erdos151.Order67.RankTwelveSupport
