import Order67ThirteenHighTwelveNoEightNoNineSevenMaximum

/-! Selected grade-nine anchors and omitted seven-spoke highs both cost effective degree. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_budget
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoA : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hCost : ∀ v ∈ H, bareDegree G v = 9 → k ≤ 7 - spokes G H v)
    (hJ : G.IsIndepSet J) (hu : u ∈ H \ J) :
    let t := (J ∩ H).card
    let d := ((J ∩ H).filter (fun v => bareDegree G v = 9)).card
    let g := (H.filter (fun v => spokes G H v = 7)).card
    (∑ v ∈ J, bareDegree G v) ≤ 5 * J.card + 3 * t + d ∧
    effective G J + bareContacts G (J \ H) u + k * d +
      (g - (t - d) - if spokes G H u = 7 then 1 else 0) ≤ 5 * J.card + 26 := by
  dsimp only
  let S := J ∩ H
  let D := S.filter (fun v => bareDegree G v = 9)
  let W := H.filter (fun v => spokes G H v = 7)
  let O := (W \ J).erase u
  have hDSub : D ⊆ S := filter_subset _ _
  have hWSub : W ⊆ H := filter_subset _ _
  have hSep : W ∩ J ⊆ S \ D := by
    intro v hv
    obtain ⟨hvW, hvJ⟩ := mem_inter.mp hv
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hvW
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ, hvH⟩, fun hvD => by
      have hv9 := (mem_filter.mp hvD).2
      have := hNoA v hvH hv7
      omega⟩
  have htD := card_le_card hDSub
  have hWCard := card_sdiff_add_card_inter W J
  have huW : u ∈ W \ J ↔ spokes G H u = 7 := by
    simp [W, (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2]
  have hOCard : O.card = (W \ J).card - if spokes G H u = 7 then 1 else 0 := by
    by_cases he : spokes G H u = 7
    · simp [O, he, card_erase_of_mem (huW.mpr he)]
    · simp [O, he, erase_eq_of_notMem (fun h => he (huW.mp h))]
  have hO : W.card - (S.card - D.card) -
      (if spokes G H u = 7 then 1 else 0) ≤ O.card := by
    have h := card_le_card hSep
    rw [card_sdiff_of_subset hDSub] at h
    omega
  have hDTerm (v : Fin 67) (hv : v ∈ D) : bareDegree G v = 9 :=
    (mem_filter.mp hv).2
  have hSDiff (v : Fin 67) (hv : v ∈ S \ D) : bareDegree G v ≤ 8 := by
    obtain ⟨hvS, hvD⟩ := mem_sdiff.mp hv
    have h := hB v (mem_inter.mp hvS).2
    have hv9 : bareDegree G v ≠ 9 := fun he => hvD (mem_filter.mpr ⟨hvS, he⟩)
    omega
  have hLow := sum_le_sum (s := J \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
  have hHigh := sum_le_sum hSDiff
  rw [sum_const, smul_eq_mul] at hLow hHigh
  rw [card_sdiff_of_subset hDSub] at hHigh
  have hDTotal : (∑ v ∈ D, bareDegree G v) = 9 * D.card := by
    rw [show (∑ v ∈ D, bareDegree G v) = ∑ _v ∈ D, (9 : ℕ) from sum_congr rfl hDTerm]
    simp [Nat.mul_comm]
  have hDPart := sum_sdiff (f := bareDegree G) hDSub
  have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ v ∈ J \ (J ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  rw [sdiff_inter_self_left] at hPart
  have hCard : (J \ H).card + S.card = J.card := card_sdiff_add_card_inter J H
  have hRaw : (∑ v ∈ J, bareDegree G v) ≤ 5 * J.card + 3 * S.card + D.card := by omega
  refine ⟨hRaw, ?_⟩
  have hDef : spokeDeficit G H J = S.card + ∑ v ∈ S, (7 - spokes G H v) := by
    unfold spokeDeficit
    change (∑ v ∈ S, (8 - spokes G H v)) = _
    calc
      _ = ∑ v ∈ S, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have := hSp v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hDCost : k * D.card ≤ ∑ v ∈ S, (7 - spokes G H v) := by
    calc
      _ = ∑ _v ∈ D, k := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ D, (7 - spokes G H v) := by
        apply sum_le_sum
        intro v hv
        have hvH := (mem_inter.mp (hDSub hv)).2
        exact hCost v hvH (hDTerm v hv)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hDSub (fun _ _ _ => Nat.zero_le _)
  have hOSub : O ⊆ (H \ J).erase u := by
    intro v hv
    obtain ⟨hvu, hv⟩ := mem_erase.mp hv
    obtain ⟨hvW, hvJ⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨hWSub hvW, hvJ⟩⟩
  have hOCost : O.card ≤ markedShortage G H J u := by
    calc
      _ = ∑ _v ∈ O, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ O, (2 - bareContacts G S v) := by
        apply sum_le_sum
        intro v hv
        have hvW := (mem_sdiff.mp (mem_of_mem_erase hv)).1
        have hv7 := (mem_filter.mp hvW).2
        have hv8 := hNoA v (hWSub hvW) hv7
        obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) v
        have hMono := card_le_card (filter_subset_filter (Bare G v) (show S ⊆ H from inter_subset_right))
        change bareContacts G S v ≤ bareContacts G H v at hMono
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hOSub (fun _ _ _ => Nat.zero_le _)
  have hBudget := ctx.marked_budget hJ hu
  change effective G J + bareContacts G (J \ H) u + spokeDeficit G H J +
    markedShortage G H J u ≤ 5 * J.card + 2 * H.card + S.card at hBudget
  change effective G J + bareContacts G (J \ H) u + k * D.card +
    (W.card - (S.card - D.card) - if spokes G H u = 7 then 1 else 0) ≤ 5 * J.card + 26
  omega

#print axioms rank_twelve_no_eight_no_nine_seven_budget
end Erdos151.Order67
