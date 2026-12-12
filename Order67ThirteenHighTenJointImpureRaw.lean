import Order67ThirteenHighTenJointMixedCaps
import Order67ThirteenHighTenJointWindow

/-! Keep the grades of a required subset of the genuine retained high extras. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J X : Finset (Fin 67)} {x : Fin 67}

theorem required_impure_extra_raw_bound (lo hi : Fin 67 → ℕ) (d : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hX : X ⊆ eligibleHighExtras G H J x)
    (hImp : ∀ y ∈ X, ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y)
    {req needed : ℕ} (hCount : req ≤ X.card) (hRaw : needed ≤ gradeBonus G H J) :
    ∃ T ⊆ X, T.card = req ∧ T ⊆ impureEligibleExtras G H J x lo hi d ∧
      needed ≤ (∑ y ∈ (J ∩ H) \ T, (hi y - 5)) +
        ∑ y ∈ T, (impureGradeCeiling (lo y) (hi y) (d y) - 5) := by
  obtain ⟨T,hTX,hCard⟩ := exists_subset_card_eq hCount
  have hSel : T ⊆ J ∩ H := fun y hy => (mem_filter.mp (hX (hTX hy))).1
  have hElig := retained_extras_fit_impure_caps hX hImp
    (fun y hy => hGrades y (mem_inter.mp hy).2) (fun y hy => hDegree y (mem_inter.mp hy).2)
  have hCap := raw_upper_with_retained_impure_grades hSel
    (fun y hy => hGrades y (mem_inter.mp hy).2) (fun y hy => hDegree y (mem_inter.mp hy).2)
    (fun y hy => hImp y (hTX hy))
  exact ⟨T,hTX,hCard,hTX.trans hElig,hRaw.trans hCap⟩

theorem actual_mixed_probe_with_impure_raw_bound {K : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hxH : x ∈ H)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y)
    (hStart : 7 ≤ bareDegree G x + K.card)
    (lo hi : Fin 67 → ℕ) (d : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y)) :
    ∃ (J : Finset (Fin 67)) (u f : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ x ∉ J ∧
      OrdinaryEnlargementChain G (ManyHigh.bareRow G x ∪ K) J u ∧
      ((J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) ∧ J.card = bareDegree G x + K.card + u ∧
      let S := J ∩ H
      let t := bareContacts G S x
      ∃ T ⊆ (K ∩ J) ∩ H, T.card = S.card - t - 2 * u ∧ T ⊆ impureEligibleExtras G H J x lo hi d ∧
        f + bareHighExcess G H J + ((bareDegree G x - u) - max 2 t) ≤
          (∑ y ∈ S \ T, (hi y - 5)) + ∑ y ∈ T, (impureGradeCeiling (lo y) (hi y) (d y) - 5) := by
  obtain ⟨J,u,f,hJ,hLoc,hxJ,hChain,hCases,hSize,_,hX,hImp,hBounds⟩ :=
    mixed_probe_root_inputs ctx hH hAlpha hHigh hxH hK hExtra hStart
  let X := (K ∩ J) ∩ H
  obtain ⟨hWidth,_,hRaw,_,_⟩ := hBounds X.card le_rfl
  refine ⟨J,u,f,hJ,hLoc,hxJ,hChain,hCases,hSize,?_⟩
  have hCount : (J ∩ H).card - bareContacts G (J ∩ H) x - 2 * u ≤ X.card := by
    have hMin := min_le_left X.card K.card
    omega
  exact required_impure_extra_raw_bound lo hi d hGrades hDegree hX hImp hCount hRaw

#print axioms required_impure_extra_raw_bound
#print axioms actual_mixed_probe_with_impure_raw_bound
end Erdos151.Order67.RankTenJoint
