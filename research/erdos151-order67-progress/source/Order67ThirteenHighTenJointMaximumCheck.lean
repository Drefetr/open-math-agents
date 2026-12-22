import Order67ThirteenHighTenJointMixedProjection
import Order67ThirteenHighTenJointWindow
import Order67TriangleFreeAtlasFiniteCheck

/-! A necessary labelled window for the original maximum independent ten. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)

def MaximumWindowBoundsOn (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (S : Finset (Fin 13)) : Prop :=
  let E := ∑ y ∈ univ \ S, ((S.filter (F.Adj y)).card - 2)
  S.card ≤ 10 ∧ 13 + E ≤ (∑ y ∈ S, (hi y - 5)) ∧
    ∀ W ∈ Icc 0 4,
      W * (13 + E) + 13 * S.card + 134 + E ≤
        (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + 170 ∧
      W * (13 + E) + 15 * S.card + 108 ≤
        (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + 170

instance (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (lo hi : Fin 13 → ℕ)
    (d l : Fin 13 → ℕ → ℕ) (S : Finset (Fin 13)) : Decidable (MaximumWindowBoundsOn F lo hi d l S) := by
  unfold MaximumWindowBoundsOn
  infer_instance

def anyMaximumWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) : Bool :=
  (atlasListSubsets (List.finRange 13)).any (fun S =>
    atlasIndependentCheck F S && decide (MaximumWindowBoundsOn F lo hi d l S))

open scoped Classical in
theorem any_maximum_window_true_of_original {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w))
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y)) :
    anyMaximumWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) = true := by
  obtain ⟨J,hJ,_,hJ10,hRaw,hWeighted⟩ := maximum_ten_probe ctx hH hAlpha hHigh
  let S := selectedLabels e J
  obtain ⟨hInd,hS⟩ := labeled_selected_shape hImage hAdj hJ
  have hSize : S.card ≤ 10 := by
    rw [hS,← hJ10]
    exact card_le_card inter_subset_left
  have hMap : S.map e = J ∩ H := selectedLabels_map hImage
  have hEx := labeled_bare_high_excess (J := J) hImage hAdj
  have hSum (f : Fin 67 → ℕ) : (∑ y ∈ S, f (e y)) = ∑ y ∈ J ∩ H, f y := by
    rw [← hMap,sum_map]
  have hBonus : gradeBonus G H J ≤ ∑ y ∈ J ∩ H, (hi y - 5) :=
    sum_le_sum (fun y hy => Nat.sub_le_sub_right (hGrades y (mem_inter.mp hy).2).2 5)
  have hAt : MaximumWindowBoundsOn F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) S := by
    unfold MaximumWindowBoundsOn
    dsimp only [Function.comp_apply]
    refine ⟨hSize,?_,?_⟩
    · rw [hEx,hSum (fun y => hi y - 5)]
      exact hRaw.trans hBonus
    · intro W _
      have hD (y : Fin 67) (hy : y ∈ J ∩ H) :=
        anchor_score_of_actual_grade (w := W) (mem_Icc.mpr (hGrades y (mem_inter.mp hy).2)) (hDegree y (mem_inter.mp hy).2)
      have hL (y : Fin 67) (hy : y ∈ J ∩ H) :=
        anchor_score_of_actual_grade (w := W) (mem_Icc.mpr (hGrades y (mem_inter.mp hy).2)) (hLow y (mem_inter.mp hy).2)
      rw [hEx,hS,hSum (fun y => anchorScore (Icc (lo y) (hi y)) (d y) W),
        hSum (fun y => anchorScore (Icc (lo y) (hi y)) (l y) W)]
      exact hWeighted W _ _ hD hL
  apply List.any_eq_true.mpr
  exact ⟨S,atlasFinset_mem_listSubsets S,Bool.and_eq_true_iff.mpr
    ⟨(atlasIndependentCheck_true_iff F S).mpr hInd,decide_eq_true hAt⟩⟩

#print axioms any_maximum_window_true_of_original
end Erdos151.Order67.RankTenJoint
