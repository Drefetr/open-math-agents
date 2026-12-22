import Order67PEmptySevenMixedIsolateThreeDoubles

/-! The marked enlargement contradiction in the exceptional three-double profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  effective_add_center_excess_le_raw omitted_of_positive_low_contacts)

set_option maxHeartbeats 1000000 in
open Classical in
theorem noP_seven_mixed_isolate_no_222000
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let R := X.filter fun y => bareContacts G U y = 0
    let A := X.filter fun y => bareContacts G U y = 2
    ∀ z ∈ U, bareContacts G H z = 0 → R.card = 3 → A.card = 3 → False := by
  intro U X R A z hz hz0 hR3 hA3
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hRX : R ⊆ X := filter_subset _ _
  have hAX : A ⊆ X := filter_subset _ _
  have hU7 : U.card = 7 := hCount
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH,hH,hU7]
  have hAR : Disjoint A R := Finset.disjoint_left.mpr fun a ha hr => by
    have h2 : bareContacts G U a = 2 := (mem_filter.mp ha).2
    have h0 : bareContacts G U a = 0 := (mem_filter.mp hr).2
    omega
  have hCover : A ∪ R = X := eq_of_subset_of_card_le (union_subset hAX hRX) (by
    rw [card_union_of_disjoint hAR,hA3,hR3,hX6])
  obtain ⟨q,hq,hq9,_,hRows,hInactive⟩ := noP_seven_mixed_isolate_three_double_rows
    hG hNo14 hH hLow hSpokes hAlpha hP hCount z hz hz0 hR3 hA3
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨hp10,hp6,hpRow⟩ := hRows p hp
  have hpX := hAX hp
  have hpH := hXH hpX
  have hp2 : bareContacts G U p = 2 := (mem_filter.mp hp).2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < bareContacts G U p)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨a,hau,hap⟩ => hpu.2 ⟨a,hap,hau⟩⟩
  have huH := hUH huU
  have hu8 := (mem_filter.mp huU).2
  have hp8 : spokes G H p ≠ 8 := by omega
  let I := bareRow G p
  let T := R.erase q
  have hT2 : T.card = 2 := by change (R.erase q).card = 2; rw [card_erase_of_mem hq,hR3]
  have hI10 : I.card = 10 := (bare_row_card p).trans hp10
  have hIH4 : (I ∩ H).card = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (I ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hIU2 : (I ∩ U).card = 2 := by
    change ((univ.filter (Bare G p)) ∩ U).card = 2
    have he : (univ.filter (Bare G p)) ∩ U = U.filter (Bare G p) := by
      ext a
      simp [and_comm]
    rw [he]
    exact hp2
  have hTI : T ⊆ I ∩ H := by
    intro a ha
    have he : a ∈ H.filter (Bare G p) := hpRow ▸ mem_union_right (U.filter (Bare G p)) ha
    obtain ⟨haH,hpa⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpa⟩,haH⟩
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent p)
  change EnlargementChain I J m at hChain
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) p
  let δ := ∑ a ∈ S, (7 - spokes G H a)
  let B := ∑ a ∈ J, bareDegree G a
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hK := enlargement_chain_high_count (H := U) hChain
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change k + ((I ∩ U) \ J).card ≤ (I ∩ U).card + 2 * m at hK
  have hR : 6 ≤ r + m := by
    let C := I \ H
    have hC6 : C.card = 6 := by
      have hh := card_sdiff_add_card_inter I H
      change C.card + (I ∩ H).card = I.card at hh
      omega
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ I))).trans hLost
    change (C \ J).card ≤ m at hLoss
    have hParts := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro a ha
      obtain ⟨haC,haJ⟩ := mem_inter.mp ha
      obtain ⟨haI,haH⟩ := mem_sdiff.mp haC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haJ,haH⟩,(mem_filter.mp haI).2⟩
    have hh : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAllR : 10 ≤ bareContacts G J p + m := by
    have hPart := card_sdiff_add_card_inter I J
    have hs : I ∩ J ⊆ J.filter (Bare G p) := fun a ha =>
      mem_filter.mpr ⟨(mem_inter.mp ha).2,(mem_filter.mp (mem_inter.mp ha).1).2⟩
    have hh : (I ∩ J).card ≤ bareContacts G J p := card_le_card hs
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ hpJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J p - 2) ≤ B at hCenter
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 7 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hh := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hpH hp8 hpJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hh
    omega
  have hRetT := card_sdiff_add_card_inter T J
  have hLostT := card_le_card (sdiff_subset_sdiff_left J hTI)
  have hTIn : T ∩ J ⊆ S := fun a ha =>
    mem_inter.mpr ⟨(mem_inter.mp ha).2,(mem_inter.mp (hTI (mem_inter.mp ha).1)).2⟩
  have hDefT : 2 * (T ∩ J).card ≤ δ := by
    have hh := sum_le_sum (s := T ∩ J) (f := fun _ => 2)
      (g := fun a => 7 - spokes G H a) (fun a ha => by
        have hh := (hInactive a (mem_inter.mp ha).1).2.2
        omega)
    rw [sum_const,smul_eq_mul] at hh
    have hs := sum_le_sum_of_subset_of_nonneg hTIn
      (f := fun a => 7 - spokes G H a) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hs
    omega
  have hEach (a : Fin 67) (haH : a ∈ H) :
      bareDegree G a ≤ 9 + (7 - spokes G H a) := by
    by_cases haU : a ∈ U
    · have := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        haH (mem_filter.mp haU).2
      omega
    · have haX : a ∈ X := mem_sdiff.mpr ⟨haH,haU⟩
      rw [← hCover] at haX
      rcases mem_union.mp haX with ha | ha
      · obtain ⟨h10,h6,_⟩ := hRows a ha
        omega
      · by_cases haq : a = q
        · subst a
          omega
        · have hh := (hInactive a (mem_erase.mpr ⟨haq,ha⟩)).2.1
          omega
  have hSum := sum_le_sum (s := S) (fun a ha => hEach a (mem_inter.mp ha).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
  change _ ≤ S.card * 9 + δ at hSum
  have hL := sum_le_sum (s := J \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
  rw [sum_const,smul_eq_mul] at hL
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ a ∈ J \ (J ∩ H), bareDegree G a) + (∑ a ∈ S, bareDegree G a) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hRaw : B ≤ 5 * J.card + 4 * S.card + δ := by omega
  have hRawRetained : (T ∩ J).Nonempty → B ≤ 5 * J.card + 4 * S.card := by
    rintro ⟨x,hx⟩
    have hX := (mem_inter.mp hx).1
    have hxJ := (mem_inter.mp hx).2
    have hCap (a : Fin 67) (ha : a ∈ S) : bareDegree G a ≤ 9 := by
      obtain ⟨haJ,haH⟩ := mem_inter.mp ha
      by_cases haU : a ∈ U
      · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP haH
          (mem_filter.mp haU).2
      · have haX : a ∈ X := mem_sdiff.mpr ⟨haH,haU⟩
        rw [← hCover] at haX
        rcases mem_union.mp haX with haA | haR
        · have hEdge : Bare G a x := by
            obtain ⟨_,_,hRow⟩ := hRows a haA
            have hx : x ∈ H.filter (Bare G a) := hRow ▸ mem_union_right (U.filter (Bare G a)) hX
            exact (mem_filter.mp hx).2
          exact False.elim (hJ haJ hxJ hEdge.1.ne hEdge.1)
        · by_cases he : a = q
          · subst a
            exact hq9.le
          · exact (hInactive a (mem_erase.mpr ⟨he,haR⟩)).2.1
    have hh := sum_le_sum hCap
    rw [sum_const,smul_eq_mul] at hh
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    change J.card = I.card + m at hSize
    have hZero : (I \ J).card = 0 := by omega
    have hIncl : I ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    have hPos : (T ∩ J).Nonempty :=
      ⟨x,mem_inter.mpr ⟨hx,hIncl ((mem_inter.mp (hTI hx)).1)⟩⟩
    have hh := hRawRetained hPos
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    have hh := hMark 74 hf
    by_cases ht : S.card ≤ 5
    · omega
    · have hPos : (T ∩ J).Nonempty := card_pos.mp (show 0 < (T ∩ J).card by omega)
      have hh := hRawRetained hPos
      omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have hh := hMark 84 hf
    by_cases ht : S.card ≤ 6
    · omega
    · by_cases ht7 : S.card = 7
      · have hPos : (T ∩ J).Nonempty := card_pos.mp (show 0 < (T ∩ J).card by omega)
        have hh := hRawRetained hPos
        omega
      · omega
  · have hCap := noP_seven_mixed_maximum_retains_at_most_two hG hNo14 hH hLow hSpokes
      hAlpha hP hCount huH hu8 hpH hp8 hup.1 hJ hn hpH hpJ
    change r ≤ 2 at hCap
    omega

#print axioms noP_seven_mixed_isolate_no_222000

end Erdos151.Order67.ThirteenHighThirteen
