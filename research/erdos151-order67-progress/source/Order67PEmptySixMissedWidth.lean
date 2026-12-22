import Order67PEmptySixMissedTerminal

/-! Width and retained spoke counts of six-hub cone terminals. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_missed_terminal_width
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J) :
    let U := H.filter fun y => spokes G H y = 8
    let S := J ∩ H
    let r := bareContacts G (J \ H) u
    let k := (J ∩ U).card
    (J.card = 11 ∨ J.card = 12) → S.card + 17 ≤ 2 * J.card →
    17 ≤ J.card + r → k ≤ 5 →
    (J.card = 11 ∧ S.card = 5 ∧ r = 6 ∧ (k = 2 ∨ k = 3)) ∨
    (J.card = 12 ∧ S.card = 7 ∧ r = 5 ∧ (k = 4 ∨ k = 5)) := by
  intro U S r k hn hWidth hRet hk
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hLowPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hLowPart
  have hrCap : r ≤ (J \ H).card := card_filter_le _ _
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + 6 + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hu hu8 huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 27 + 2 * k at hm
    have hU6 : U.card = 6 := hCount
    omega
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hContact : r ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨hSoft,hHard⟩ := noP_raw_upper_from_grade_bounds (J := J)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hHard
  have hDegreeEleven : (∀ x ∈ S \ U, bareDegree G x ≤ 11) →
      B + 2 * k ≤ 5 * J.card + 6 * S.card := by
    intro h11
    have hB (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x + (if x ∈ U then 2 else 0) ≤ 11 := by
      by_cases hxU : x ∈ U
      · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
          (mem_inter.mp hx).2 (mem_filter.mp hxU).2
        simp [hxU,h9]
      · simpa [hxU] using h11 x (mem_sdiff.mpr ⟨hx,hxU⟩)
    have hSplit : S.filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [S, mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hSum := sum_le_sum hB
    rw [sum_add_distrib,← sum_filter,hSplit,sum_const,smul_eq_mul,sum_const,smul_eq_mul] at hSum
    change (∑ x ∈ S, bareDegree G x) + k * 2 ≤ S.card * 11 at hSum
    have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hL
    have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hRaw
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hRaw
    omega
  have hGradeTwelve (f : ℕ) (hf : f ≤ effective G J)
      (hs5 : 5 ≤ S.card) (hTight : 5 * J.card + 6 * S.card < B + 2 * k) :
      f + (r - 1) ≤ B := by
    have hExists : ∃ x ∈ S \ U, 12 ≤ bareDegree G x := by
      by_contra! hNone
      have hh := hDegreeEleven (fun x hx => by have := hNone x hx; omega)
      omega
    obtain ⟨x,hx,hx12⟩ := hExists
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp (mem_sdiff.mp hx).1
    have hb : bareDegree G x = 12 := by
      have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
      have hNe := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      omega
    have hx4 := noP_six_eighter_grade_twelve_spokes_le_four hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hxH hb
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hSub : H.filter (Bare G x) ⊆ H \ J := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hyH,fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1⟩
    have hOmit := card_sdiff_add_card_inter H J
    rw [inter_comm H J,hH] at hOmit
    change (H \ J).card + S.card = 13 at hOmit
    have hEq : H.filter (Bare G x) = H \ J := eq_of_subset_of_card_le hSub (by
      change (H \ J).card ≤ bareContacts G H x
      omega)
    have hxu := (mem_filter.mp (hEq.symm ▸ mem_sdiff.mpr ⟨hu,huJ⟩)).2
    have hux : Bare G u x :=
      ⟨hxu.1.symm,fun ⟨y,hyu,hyx⟩ => hxu.2 ⟨y,hyx,hyu⟩⟩
    exact cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hxJ,hxH⟩) hux hf
  rcases hn with h11 | h12
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h11
    have hm := hMark 74 hf
    have ht5 : S.card = 5 := by omega
    have hk2 : 2 ≤ k := by omega
    have hk4 : k ≠ 4 := by
      intro he
      have hRaw := hGradeTwelve 74 hf (by omega) (by omega)
      omega
    exact Or.inl ⟨h11,ht5,by omega,by omega⟩
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
    have hm := hMark 84 hf
    have ht6 : 6 ≤ S.card := by omega
    have ht7 : S.card = 7 := by
      by_contra hn7
      have hRaw := hGradeTwelve 84 hf (by omega) (by omega)
      omega
    exact Or.inr ⟨h12,ht7,by omega,by omega⟩

#print axioms noP_six_missed_terminal_width
end Erdos151.Order67.ThirteenHighThirteen
