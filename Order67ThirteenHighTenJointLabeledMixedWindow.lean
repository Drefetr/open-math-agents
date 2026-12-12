import Order67ThirteenHighTenJointRawLabels
import Order67ThirteenHighTenJointDegreeRefinement

/-! Necessary mixed-probe inequalities on a labelled thirteen-high shape. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

def MixedWindowBoundsOn (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13)
    (a j n u f : ℕ) (S : Finset (Fin 13)) (lowOnly : Bool := false) : Prop :=
  n = j + u ∧
    let t := (S.filter (F.Adj i)).card
    let w := if lowOnly then 0 else (mixedEligibleLabels F S i lo hi d).card
    let q := j - u - t - min w (j - a)
    let E := ∑ y ∈ univ \ S, ((S.filter (F.Adj y)).card - 2)
    let needed := f + E + ((a - u) - max 2 t)
    (univ.filter (F.Adj i)).card ≤ t + u ∧ S.card ≤ t + 2 * u + min w (j - a) ∧
    S.card ≤ n ∧ MixedRawOn F S i lo hi d (S.card - t - 2 * u) needed ∧
    ∀ W ∈ Icc 0 4,
      W * needed + 13 * S.card + 134 + E + ((j - u) - max 2 t) ≤
        (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (d y) W) + 17 * n ∧
      W * needed + 15 * S.card + 108 + q ≤
        (∑ y ∈ S, anchorScore (Icc (lo y) (hi y)) (l y) W) + 17 * n

def MixedWindowOn (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j : ℕ) (lowOnly : Bool := false) : Prop :=
  ∃ (S : Finset (Fin 13)) (n u f : ℕ), AtlasIndependentMask F S ∧ i ∉ S ∧
    ((n = 9 ∧ f = 7) ∨ (n = 10 ∧ f = 13)) ∧ MixedWindowBoundsOn F lo hi d l i a j n u f S lowOnly

theorem mixed_window_of_actual_start {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (hK : G.IsIndepSet K) (hExtra : ∀ y ∈ K, G.Adj (e i) y ∧ ¬ Bare G (e i) y)
    (hStart : 7 ≤ bareDegree G (e i) + K.card)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    (lowOnly : Bool := false) (hLowOnly : lowOnly = true → K ⊆ lows H := by simp) :
    MixedWindowOn F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i (bareDegree G (e i)) (bareDegree G (e i) + K.card) lowOnly := by
  have hiH : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨J,u,f,hJ,hLoc,hxJ,hCase,hSize,hCross,hWidth,⟨T,hEligible,hCount,hNeeded⟩,hScores⟩ :=
    weighted_mixed_probe_with_impure_subset ctx hH hAlpha hHigh hiH hK hExtra hStart lo hi d l hGrades hDegree hLow lowOnly hLowOnly
  let S := selectedLabels e J
  let x := e i
  obtain ⟨hInd,hS⟩ := labeled_selected_shape hImage hAdj hJ
  have hiO : i ∉ S := fun h => hxJ (mem_filter.mp h).2
  have ht : (S.filter (F.Adj i)).card = bareContacts G (J ∩ H) x := by
    rw [labeled_contacts hAdj S i]
    change bareContacts G ((selectedLabels e J).map e) x = _
    rw [selectedLabels_map hImage]
  have hh : (univ.filter (F.Adj i)).card = bareContacts G H x := by
    rw [labeled_contacts hAdj univ i,hImage]
  have he := labeled_bare_high_excess (J := J) hImage hAdj
  have hw := congrArg card (labeled_mixed_eligible_extras (J := J) hImage hAdj i lo hi d)
  rw [card_map] at hw
  have hSplit : bareDegree G x + K.card - bareDegree G x = K.card := Nat.add_sub_cancel_left _ _
  have hDsum (W : ℕ) : (∑ y ∈ S, anchorScore (Icc (lo (e y)) (hi (e y))) (d (e y)) W) =
      ∑ y ∈ J ∩ H, anchorScore (Icc (lo y) (hi y)) (d y) W := by
    rw [← selectedLabels_map (J := J) hImage,sum_map]
  have hLsum (W : ℕ) : (∑ y ∈ S, anchorScore (Icc (lo (e y)) (hi (e y))) (l (e y)) W) =
      ∑ y ∈ J ∩ H, anchorScore (Icc (lo y) (hi y)) (l y) W := by
    rw [← selectedLabels_map (J := J) hImage,sum_map]
  have hRaw := mixed_raw_of_selected_extras hImage hAdj i lo hi d hEligible hCount hNeeded
  refine ⟨S,J.card,u,f,hInd,hiO,hCase,?_⟩
  unfold MixedWindowBoundsOn
  refine ⟨hSize,?_⟩
  dsimp only
  change (univ.filter (F.Adj i)).card ≤ (S.filter (F.Adj i)).card + u ∧ _
  rw [hh,ht,hS,hw,he]
  change bareContacts G H x ≤ bareContacts G (J ∩ H) x + u ∧ _
  have hSplit' : bareDegree G (e i) + K.card - bareDegree G (e i) = K.card := hSplit
  rw [hSplit']
  exact ⟨hCross,hWidth,card_le_card inter_subset_left,hRaw,fun W _ => by simpa only [Function.comp_apply,hDsum W,hLsum W] using hScores W⟩

#print axioms mixed_window_of_actual_start

open TwelveHighEleven (nonbareOrdinary)

theorem nonbare_independence_cap_of_rejected_mixed_windows {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a k : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a)
    (hReject : ∀ j, a + k < j → j ≤ 10 → ¬ MixedWindowOn F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j) :
    ∀ K ⊆ nonbareOrdinary G (e i), G.IsIndepSet K → K.card ≤ k := by
  intro K hSub hK
  by_contra! hTooMany
  have hSize := independent_extras_grade_budget hAlpha hK hSub
  have hExtra (y : Fin 67) (hy : y ∈ K) : G.Adj (e i) y ∧ ¬ Bare G (e i) y := by
    obtain ⟨hyN,hyNot⟩ := mem_filter.mp (hSub hy)
    exact ⟨(G.mem_neighborFinset (e i) y).mp hyN,hyNot⟩
  have hWindow := mixed_window_of_actual_start ctx hH hAlpha hHigh hImage hAdj i hK hExtra
    (by omega) lo hi d l hGrades hDegree hLow
  rw [ha] at hWindow hSize
  exact hReject (a + K.card) (by omega) hSize hWindow

#print axioms nonbare_independence_cap_of_rejected_mixed_windows

theorem nonbare_low_independence_cap_of_rejected_mixed_windows {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a k : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a)
    (hReject : ∀ j, a + k < j → j ≤ 10 → ¬ MixedWindowOn F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j true) :
    ∀ K ⊆ nonbareOrdinary G (e i) ∩ lows H, G.IsIndepSet K → K.card ≤ k := by
  intro K hSub hK
  by_contra! hTooMany
  have hSize := independent_extras_grade_budget hAlpha hK (hSub.trans inter_subset_left)
  have hExtra (y : Fin 67) (hy : y ∈ K) : G.Adj (e i) y ∧ ¬ Bare G (e i) y := by
    obtain ⟨hyN,hyNot⟩ := mem_filter.mp (mem_inter.mp (hSub hy)).1
    exact ⟨(G.mem_neighborFinset (e i) y).mp hyN,hyNot⟩
  have hWindow := mixed_window_of_actual_start ctx hH hAlpha hHigh hImage hAdj i hK hExtra
    (by omega) lo hi d l hGrades hDegree hLow true (fun _ => hSub.trans inter_subset_right)
  rw [ha] at hWindow hSize
  exact hReject (a + K.card) (by omega) hSize hWindow

#print axioms nonbare_low_independence_cap_of_rejected_mixed_windows
end Erdos151.Order67.RankTenJoint
