import Order67PEmptySevenMixedFinish
import Order67PEmptyNineComplete

/-! Remaining empty-P hub counts and the initial six-hub grade restriction. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  effective_add_center_excess_le_raw omitted_of_positive_low_contacts)

open Classical in
theorem noP_remaining_eight_spoke_hub_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let n := (H.filter fun y => spokes G H y = 8).card
    n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 := by
  obtain ⟨h4,h8⟩ := noP_eight_spoke_count_four_through_eight
    hG hNo14 hH hLow hSpokes hAlpha hP
  have h7 : (H.filter (fun y => spokes G H y = 8)).card ≠ 7 :=
    noP_seven_eight_spoke_hubs_impossible hG hNo14 hH hLow hSpokes hAlpha hP
  let n := (H.filter fun y => spokes G H y = 8).card
  change 4 ≤ n at h4
  change n ≤ 8 at h8
  change n ≠ 7 at h7
  change n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8
  omega

open Classical in
theorem noP_raw_upper_from_grade_bounds
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun y => spokes G H y = 8
    let S := J ∩ H
    let k := (J ∩ U).card
    let B := ∑ x ∈ J, bareDegree G x
    let δ := ∑ x ∈ S, (7 - spokes G H x)
    B + k ≤ 5 * J.card + 5 * S.card + δ ∧
      B + 3 * k ≤ 5 * J.card + 7 * S.card := by
  intro U S k B δ
  have hGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 12 := by
    have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hNe := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP (mem_inter.mp hx).2
    omega
  have hS9 (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 + (7 - spokes G H x) := by
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h8 := (mem_filter.mp hxU).2
      simp only [hxU,if_true]
      omega
    · simp only [hxU,if_false]
      omega
  have hSU : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hIndicator (d : ℕ) : (∑ x ∈ S, (if x ∈ U then d else 0)) = k * d := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul]
  have hHigh := sum_le_sum hS9
  rw [sum_add_distrib,sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHigh
  change (∑ x ∈ S, bareDegree G x) + k * 1 ≤ S.card * 10 + δ at hHigh
  have hHard (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 3 else 0) ≤ 12 := by
    split
    · have hxU : x ∈ U := by assumption
      have hx8 := (mem_filter.mp hxU).2
      have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_inter.mp hx).2
      omega
    · simpa using hGrade x hx
  have hHighHard := sum_le_sum hHard
  rw [sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHighHard
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hRaw
  change (∑ x ∈ S, bareDegree G x) + k * 3 ≤ S.card * 12 at hHighHard
  have hRawSoft : B + k ≤ 5 * J.card + 5 * S.card + δ := by omega
  have hRawHard : B + 3 * k ≤ 5 * J.card + 7 * S.card := by omega
  exact ⟨hRawSoft,hRawHard⟩

open Classical in
theorem noP_six_eighter_no_large_grade_with_sum_seventeen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H)
    (hGrade : bareDegree G u = 11 ∨ bareDegree G u = 12)
    (hSum : bareDegree G u + spokes G H u = 17) :
    False := by
  have hu11 : 11 ≤ bareDegree G u := by omega
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA : A.card = bareDegree G u := bare_row_card u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSL : S.card + spokes G H u ≤ bareDegree G u + 2 * m := by change (J ∩ H).card + spokes G H u ≤ _; omega
  have hR : spokes G H u ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = spokes G H u := by change (A \ H).card = _; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAllR : bareDegree G u ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + 6 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    have hU6 : U.card = 6 := hCount
    omega
  have hK : k ≤ 6 := (card_le_card inter_subset_right).trans_eq hCount
  obtain ⟨hRawSoft,hRawHard⟩ := noP_raw_upper_from_grade_bounds (J := J)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hRawSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hRawHard

  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    have hFloor : 74 ≤ effective G J := hf
    omega
  · have hf := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have hFloor : 84 ≤ effective G J := hf
    have hk6 : k = 6 := by omega
    omega
  · have hf := effective_floor_at_independent_thirteen hNo14 hJ h
    have hm := hMark 95 hf
    omega

open Classical in
theorem noP_six_eighter_no_eleven_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    bareDegree G u ≠ 11 := fun hb =>
  noP_six_eighter_no_large_grade_with_sum_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hu (Or.inl hb) (by omega)

open Classical in
theorem noP_six_eighter_grade_twelve_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 12) :
    spokes G H u ≤ 4 := by
  have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
  by_contra! h
  exact noP_six_eighter_no_large_grade_with_sum_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hu (Or.inr hb) (by omega)

#print axioms noP_remaining_eight_spoke_hub_counts
#print axioms noP_six_eighter_no_eleven_six
#print axioms noP_six_eighter_grade_twelve_spokes_le_four
end Erdos151.Order67.ThirteenHighThirteen
