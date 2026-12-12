import Order67ThirteenHighTenJointWindow
import Order67ThirteenHighTenJointImpureRaw

/-! The weighted mixed-window test preserves an actual enlarged probe. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {x : Fin 67}

theorem weighted_mixed_probe_with_impure_subset (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hxH : x ∈ H)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y)
    (hStart : 7 ≤ bareDegree G x + K.card)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    (lowOnly : Bool := false) (hLowOnly : lowOnly = true → K ⊆ lows H := by simp) :
    ∃ (J : Finset (Fin 67)) (u f : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ x ∉ J ∧
      ((J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) ∧
      let a := bareDegree G x
      let j := a + K.card
      let S := J ∩ H
      let t := bareContacts G S x
      let w := if lowOnly then 0 else (impureEligibleExtras G H J x lo hi d).card
      let q := j - u - t - min w K.card
      let E := bareHighExcess G H J
      let needed := f + E + ((a - u) - max 2 t)
      J.card = j + u ∧ bareContacts G H x ≤ t + u ∧ S.card ≤ t + 2 * u + min w K.card ∧
      (∃ T ⊆ impureEligibleExtras G H J x lo hi d, T.card = S.card - t - 2 * u ∧
        needed ≤ (∑ y ∈ S \ T, (hi y - 5)) + ∑ y ∈ T, (impureGradeCeiling (lo y) (hi y) (d y) - 5)) ∧
      (∀ W : ℕ,
        W * needed + 13 * S.card + 134 + E + ((j - u) - max 2 t) ≤
          (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + 17 * J.card ∧
        W * needed + 15 * S.card + 108 + q ≤
          (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + 17 * J.card) := by
  obtain ⟨J,u,f,hJ,hLoc,hxJ,_,hCase,hSize,hCross,hF,hImp,hBounds⟩ :=
    mixed_probe_root_inputs ctx hH hAlpha hHigh hxH hK hExtra hStart
  let S := J ∩ H
  let t := bareContacts G S x
  let w := if lowOnly then 0 else (impureEligibleExtras G H J x lo hi d).card
  have hw : ((K ∩ J) ∩ H).card ≤ w := by
    cases lowOnly
    · exact card_le_card (retained_extras_fit_impure_caps hF hImp
        (fun y hy => hGrades y (mem_inter.mp hy).2) (fun y hy => hDegree y (mem_inter.mp hy).2))
    · have hEmpty : (K ∩ J) ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy =>
        (mem_sdiff.mp (hLowOnly rfl (mem_inter.mp (mem_inter.mp hy).1).1)).2 (mem_inter.mp hy).2)
      simp [w,hEmpty]
  obtain ⟨hWidth,_,hRaw,hOrd,hLowCost⟩ := hBounds w hw
  let X := (K ∩ J) ∩ H
  have hWX := (hBounds X.card le_rfl).1
  have hCount : (J ∩ H).card - bareContacts G (J ∩ H) x - 2 * u ≤ X.card := by
    have hMin := min_le_left X.card K.card
    omega
  obtain ⟨T,_,hCard,hElig,hBound⟩ := required_impure_extra_raw_bound lo hi d hGrades hDegree hF hImp hCount hRaw
  refine ⟨J,u,f,hJ,hLoc,hxJ,hCase,hSize,hCross,hWidth,⟨T,hElig,hCard,hBound⟩,?_⟩
  intro W
  have hD : ∀ y, G.degree y ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨T,hT,hSafe⟩ => (by omega : ¬ T.card ≤ 13) (ctx.no14 T hSafe))
  have hL (y : Fin 67) : ordinaryContacts G (lows H) y ≤ 15 := by
    have h := degree_partition G H y
    have hh := hD y
    omega
  have hDS := sum_weighted_anchor_bound (G := G) (H := H) (I := J) W 13 (fun y => G.degree y)
    (fun y => anchorScore (Icc (lo y) (hi y)) (d y) W) (fun y _ => hD y)
    (fun y hy => anchor_score_of_actual_grade (mem_Icc.mpr (hGrades y (mem_inter.mp hy).2)) (hDegree y (mem_inter.mp hy).2))
  have hLS := sum_weighted_anchor_bound (G := G) (H := H) (I := J) W 15 (ordinaryContacts G (lows H))
    (fun y => anchorScore (Icc (lo y) (hi y)) (l y) W) (fun y _ => hL y)
    (fun y hy => anchor_score_of_actual_grade (mem_Icc.mpr (hGrades y (mem_inter.mp hy).2)) (hLow y (mem_inter.mp hy).2))
  change W * gradeBonus G H J + 13 * S.card ≤
    (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + ordinaryCost G H J at hDS
  change W * gradeBonus G H J + 15 * S.card ≤
    (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + lowCost G H J at hLS
  let a := bareDegree G x
  let j := a + K.card
  let E := bareHighExcess G H J
  let needed := f + E + ((a - u) - max 2 t)
  let q := j - u - t - min w K.card
  change needed ≤ gradeBonus G H J at hRaw
  change 134 + ordinaryCost G H J + E + ((j - u) - max 2 t) ≤ 17 * J.card at hOrd
  change 108 + lowCost G H J + q ≤ 17 * J.card at hLowCost
  have hW := Nat.mul_le_mul_left W hRaw
  change W * needed + 13 * S.card + 134 + E + ((j - u) - max 2 t) ≤
      (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + 17 * J.card ∧
    W * needed + 15 * S.card + 108 + q ≤
      (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + 17 * J.card
  exact ⟨by omega,by omega⟩

theorem weighted_mixed_probe_under_caps (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hxH : x ∈ H)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y)
    (hStart : 7 ≤ bareDegree G x + K.card)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    (lowOnly : Bool := false) (hLowOnly : lowOnly = true → K ⊆ lows H := by simp) :
    ∃ (J : Finset (Fin 67)) (u f : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ x ∉ J ∧
      ((J.card = 9 ∧ f = 7) ∨ (J.card = 10 ∧ f = 13)) ∧
      let a := bareDegree G x
      let j := a + K.card
      let S := J ∩ H
      let t := bareContacts G S x
      let w := if lowOnly then 0 else (impureEligibleExtras G H J x lo hi d).card
      let q := j - u - t - min w K.card
      let E := bareHighExcess G H J
      let needed := f + E + ((a - u) - max 2 t)
      J.card = j + u ∧ bareContacts G H x ≤ t + u ∧ S.card ≤ t + 2 * u + min w K.card ∧
      (∀ W : ℕ,
        W * needed + 13 * S.card + 134 + E + ((j - u) - max 2 t) ≤
          (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + 17 * J.card ∧
        W * needed + 15 * S.card + 108 + q ≤
          (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + 17 * J.card) := by
  obtain ⟨J,u,f,hJ,hLoc,hxJ,hCase,hSize,hCross,hWidth,_,hW⟩ :=
    weighted_mixed_probe_with_impure_subset ctx hH hAlpha hHigh hxH hK hExtra hStart lo hi d l
      hGrades hDegree hLow lowOnly hLowOnly
  exact ⟨J,u,f,hJ,hLoc,hxJ,hCase,hSize,hCross,hWidth,hW⟩

#print axioms weighted_mixed_probe_with_impure_subset
#print axioms weighted_mixed_probe_under_caps
end Erdos151.Order67.RankTenJoint
