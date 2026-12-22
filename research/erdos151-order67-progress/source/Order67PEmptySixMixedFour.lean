import Order67PEmptySixMixedBare

/-! Exact grades and crossing quotas in a four-hub bare mixed terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_four_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (_hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J) (hv : v ∈ J ∩ H)
    (huv : Bare G u v) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
      ≤ 2 * (J ∩ U).card →
    (∑ x ∈ J, bareDegree G x) = 88 ∧ bareRemainingExcess G H J u = 0 ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9 ∧ (spokes G H x = 7 ∨ spokes G H x = 8)) ∧
      (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) := by
  intro U hk hBudget
  let S := J ∩ H
  let O := (H \ J).erase u
  let D (x : Fin 67) := if x ∈ H then 9 else 5
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  let sh (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  change δ + bareRemainingExcess G H J u + (∑ y ∈ O, sh y) + 8 ≤ 2 * (J ∩ U).card at hBudget
  have hDef : δ = 0 := by omega
  have hSp (x : Fin 67) (hx : x ∈ S) : spokes G H x = 7 ∨ spokes G H x = 8 := by
    have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hx
    change 7 - spokes G H x ≤ δ at hh
    have hs := hSpokes x (mem_inter.mp hx).2
    omega
  have hEach (x : Fin 67) (hx : x ∈ J) : bareDegree G x ≤ D x := by
    by_cases hxH : x ∈ H
    · have hs := hSp x (mem_inter.mpr ⟨hx,hxH⟩)
      simp only [D,if_pos hxH]
      rcases hs with h7 | h8
      · have h10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
        have hn10 : bareDegree G x ≠ 10 := noP_six_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP
          hCount hxH h7
        omega
      · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH h8
    · simpa [D,hxH] using hLow x hxH
  have hTotal : ∑ x ∈ J, D x = 88 := by
    have hAll := sum_sdiff (f := D) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hAll
    have hHi : ∑ x ∈ J ∩ H, D x = 7 * 9 := by
      rw [sum_congr rfl (fun x hx => show D x = 9 by simp [D,(mem_inter.mp hx).2])]
      rw [sum_const,smul_eq_mul,ht]
    have hPart := card_sdiff_add_card_inter J H
    have hL5 : (J \ H).card = 5 := by omega
    have hLo : ∑ x ∈ J \ H, D x = 5 * 5 := by
      rw [sum_congr rfl (fun x hx => show D x = 5 by simp [D,(mem_sdiff.mp hx).2])]
      rw [sum_const,smul_eq_mul,hL5]
    omega
  have hUp := sum_le_sum hEach
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
  have hDown := cone_terminal_raw_ge_floor_add_retained hJ huJ hv huv hf
  change B ≤ ∑ x ∈ J, D x at hUp
  change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hDown
  have hB : B = 88 := by omega
  have hExact := (sum_eq_sum_iff_of_le hEach).mp (hB.trans hTotal.symm)
  refine ⟨hB,by omega,?_,?_⟩
  · intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    exact ⟨by simpa [D,hxH] using hExact x hxJ,hSp x hx⟩
  · intro y hy
    have hs := single_le_sum (s := O) (f := sh) (fun _ _ => Nat.zero_le _) hy
    have h0 : sh y = 0 := by omega
    change 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0) = 0 at h0
    by_cases hyU : y ∈ U <;> simp [hyU] at h0 ⊢ <;> omega

#print axioms noP_six_bare_mixed_four_profile

open Classical in
theorem noP_six_bare_mixed_four_all_hubs_grade_nine
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J) (hv : v ∈ J ∩ H)
    (huv : Bare G u v) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
      ≤ 2 * (J ∩ U).card →
    ∀ y ∈ U, bareDegree G y = 9 := by
  intro U hk hb y hy
  obtain ⟨_,_,hSelected,hQuota⟩ :=
    noP_six_bare_mixed_four_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu8 hJ hLocal huJ hv huv hn ht hr hk hb
  obtain ⟨hyH,hy8⟩ := mem_filter.mp hy
  by_cases hyJ : y ∈ J
  · exact (hSelected y (mem_inter.mpr ⟨hyJ,hyH⟩)).1
  have hy9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hyH hy8
  have ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) y
  have hPos : 0 < bareContacts G H y := by
    by_cases hyu : y = u
    · subst y
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨(mem_inter.mp hv).2,huv⟩⟩
    · have hq := hQuota y (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩)
      change (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y at hq
      rw [if_pos hy] at hq
      exact hq.trans (card_le_card (filter_subset_filter _ inter_subset_right))
  omega

#print axioms noP_six_bare_mixed_four_all_hubs_grade_nine
end Erdos151.Order67.ThirteenHighThirteen