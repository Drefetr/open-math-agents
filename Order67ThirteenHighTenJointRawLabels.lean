import Order67ThirteenHighTenJointMixedProjection
import Order67ThirteenHighTenJointImpureRaw

/-! The same retained subset supplies both the impurity condition and its raw grade cap. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

def MixedRawOn (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (S : Finset (Fin 13)) (i : Fin 13)
    (lo hi : Fin 13 → ℕ) (d : Fin 13 → ℕ → ℕ) (req needed : ℕ) : Prop :=
  ∃ T ∈ (mixedEligibleLabels F S i lo hi d).powersetCard req,
    needed ≤ (∑ y ∈ S \ T, (hi y - 5)) + ∑ y ∈ T, (impureGradeCeiling (lo y) (hi y) (d y) - 5)

instance (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (S : Finset (Fin 13)) (i : Fin 13)
    (lo hi : Fin 13 → ℕ) (d : Fin 13 → ℕ → ℕ) (req needed : ℕ) :
    Decidable (MixedRawOn F S i lo hi d req needed) := by
  unfold MixedRawOn
  infer_instance

theorem mixed_raw_of_selected_extras {G : SimpleGraph (Fin 67)} {H J T : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (lo hi : Fin 67 → ℕ) (d : Fin 67 → ℕ → ℕ) {req needed : ℕ}
    (hElig : T ⊆ impureEligibleExtras G H J (e i) lo hi d) (hCount : T.card = req)
    (hRaw : needed ≤ (∑ y ∈ (J ∩ H) \ T, (hi y - 5)) +
      ∑ y ∈ T, (impureGradeCeiling (lo y) (hi y) (d y) - 5)) :
    MixedRawOn F (selectedLabels e J) i (lo ∘ e) (hi ∘ e) (d ∘ e) req needed := by
  let E := mixedEligibleLabels F (selectedLabels e J) i (lo ∘ e) (hi ∘ e) (d ∘ e)
  let U := E.filter (fun y => e y ∈ T)
  have hE : E.map e = impureEligibleExtras G H J (e i) lo hi d := labeled_mixed_eligible_extras hImage hAdj i lo hi d
  have hU : U.map e = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hz).2
    · intro hy
      have he := hElig hy
      rw [← hE] at he
      obtain ⟨z,hz,rfl⟩ := mem_map.mp he
      exact mem_map.mpr ⟨z,mem_filter.mpr ⟨hz,hy⟩,rfl⟩
  have hCard : U.card = req := by rw [← hCount,← hU,card_map]
  refine ⟨U,mem_powersetCard.mpr ⟨filter_subset _ _,hCard⟩,?_⟩
  have hS : ((selectedLabels e J) \ U).map e = (J ∩ H) \ T := by rw [Finset.map_sdiff,selectedLabels_map hImage,hU]
  rw [← hS,← hU,sum_map,sum_map] at hRaw
  exact hRaw

#print axioms mixed_raw_of_selected_extras
end Erdos151.Order67.RankTenJoint
