import Order67PEmptyNoGradeTwelve
import Order67PEmptyLowPuritySuccessors

/-! The empty-P grade caps at counts nine and higher. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
private theorem noP_grade_eleven_four_U_neighbors_false
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hAU : 4 ≤ (bareRow G u ∩ H.filter (fun y => spokes G H y = 8)).card) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hU8 : U.card = 8 := hCount
  have hAU' : 4 ≤ (A ∩ U).card := hAU
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (A ∩ U).card)
  obtain ⟨hvA,hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH,hv8⟩ := mem_filter.mp hvU
  have huv : Bare G u v := (mem_filter.mp hvA).2
  have hvu : Bare G v u :=
    ⟨huv.1.symm, fun ⟨z,hzv,hzu⟩ => huv.2 ⟨z,hzu,hzv⟩⟩
  obtain ⟨K,hKI,hKL,huK,hvK,hn10,hn13,htK,hrK⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP
      hvH hv8 hu huv.1.symm
  let t := (K ∩ H).card
  let k := (K ∩ U).card
  let r := bareContacts G (K \ H) v
  let δ := ∑ x ∈ K ∩ H, (7 - spokes G H x)
  have hMiss : K ∩ U ⊆ U \ (A ∩ U) := by
    intro x hx
    obtain ⟨hxK,hxU⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hxU,?_⟩
    intro hxA
    have he := (mem_filter.mp (mem_inter.mp hxA).1).2.1
    exact hKI huK hxK he.ne he
  have hk : k ≤ 4 := by
    have hLe := card_le_card hMiss
    rw [card_sdiff_of_subset inter_subset_right,hU8] at hLe
    exact hLe.trans (by omega)
  have hkT : k ≤ t := card_le_card (fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩)
  have hDef : 1 ≤ δ := by
    have hOne := single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huK,hu⟩)
    change 7 - spokes G H u ≤ δ at hOne
    omega
  change t + 17 ≤ 2 * K.card at htK
  change 17 ≤ K.card + r at hrK
  have hMarked (f : ℕ) (hf : f ≤ effective G K) :
      f + 8 + r + δ ≤ 5 * K.card + 27 + 2 * k := by
    have hs := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha
      hP hKI hvH hv8 hvK hf
    change f + U.card + r + δ + _ ≤ 5 * K.card + 27 + 2 * k at hs
    omega
  have hB := noP_raw_sum_selected_U_discount (I := K) hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ x ∈ K, bareDegree G x) + k ≤ 5 * K.card + 5 * t + δ at hB
  have hRank : K.card = 10 ∨ K.card = 11 ∨ K.card = 12 ∨ K.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn
  · have hf : 63 ≤ effective G K := effective_floor_at_local_ten hG hNo14 hKI hKL hn
    have hm := hMarked 63 hf
    have he := cone_terminal_raw_ge_floor_add_retained hKI hvK
      (mem_inter.mpr ⟨huK,hu⟩) hvu hf
    change 63 + (r - 1) ≤ _ at he
    omega
  · have hf : 74 ≤ effective G K := effective_floor_at_local_eleven hG hNo14 hKI hKL hn
    have hm := hMarked 74 hf
    have he := cone_terminal_raw_ge_floor_add_retained hKI hvK
      (mem_inter.mpr ⟨huK,hu⟩) hvu hf
    change 74 + (r - 1) ≤ _ at he
    omega
  · have := hMarked 84 (effective_floor_at_local_twelve hG hNo14 hKI hKL hn)
    omega
  · have := hMarked 95 (effective_floor_at_independent_thirteen hNo14 hKI hn)
    omega

open Classical in
theorem noP_grade_caps_of_eight_spoke_count_ge_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter (fun y => spokes G H y = 8)).card) :
    (∀ u ∈ H, bareDegree G u ≤ 11) ∧
      ∀ u ∈ H, 6 ≤ spokes G H u → bareDegree G u ≤ 10 := by
  have hGrade (u : Fin 67) (hu : u ∈ H) : bareDegree G u ≤ 11 := by
    have hTop := (bare_degree_le_independence_number G u).trans_eq hAlpha
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hu
    have h12 := noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hu
    omega
  refine ⟨hGrade, ?_⟩
  intro u hu hc
  by_contra! h
  have hb : bareDegree G u = 11 := by have := hGrade u hu; omega
  have hc6 : spokes G H u = 6 := by
    have := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    omega
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA11 : A.card = 11 := (bare_row_card u).trans hb
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hAS : (A ∩ H).card = 5 := by omega
  have hAL : (A \ H).card = 6 := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let S := J ∩ H
  have hRetain : 6 ≤ r + m := by
    let C := A \ H
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    have hC6 : C.card = 6 := hAL
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hRawContact : 11 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  have hCountU : 7 ≤ U.card := hCount
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ
      hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hU9 (x : Fin 67) (hx : x ∈ J ∩ U) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hSubU : J ∩ U ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hHigh : (∑ x ∈ S, bareDegree G x) + 2 * k ≤ 11 * S.card := by
    have h9 := sum_le_sum hU9
    have h11 := sum_le_sum (s := S \ (J ∩ U))
      (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rw [sum_const, smul_eq_mul] at h9 h11
    have hSum := sum_sdiff (f := bareDegree G) hSubU
    have hPart := card_sdiff_add_card_inter S (J ∩ U)
    rw [inter_eq_right.mpr hSubU] at hPart
    change _ ≤ k * 9 at h9
    change (S \ (J ∩ U)).card + k = S.card at hPart
    omega
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hSum := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
  change S.card + _ ≤ (A ∩ H).card + 2 * m at hWidth
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have hAdjusted := noP_raw_sum_selected_U_discount (I := J)
      hG hNo14 hH hLow hSpokes hAlpha hP
    change (∑ x ∈ J, bareDegree G x) + k ≤ 5 * J.card + 5 * S.card + δ at hAdjusted
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hm := hMark 95 hf
    have hkU : k ≤ U.card := card_le_card inter_subset_right
    have hp : U.card = 8 ∧ k = 8 ∧ r = 4 ∧ S.card = 9 := by omega
    have hAInt : A ∩ J = J.filter (Bare G u) := by
      ext x
      simp only [A,bareRow,mem_filter,mem_univ,true_and,mem_inter,and_comm]
    have hLowInt : (A ∩ J) \ H = (J \ H).filter (Bare G u) := by
      ext x
      rw [hAInt]
      simp only [mem_filter,mem_sdiff]
      tauto
    have hHighInt := card_sdiff_add_card_inter (A ∩ J) H
    rw [hLowInt,hAInt] at hHighInt
    change r + ((J.filter (Bare G u)) ∩ H).card = bareContacts G J u at hHighInt
    have hOut : ((J.filter (Bare G u)) ∩ H) \ U ⊆ S \ (J ∩ U) := by
      intro x hx
      obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
      obtain ⟨hxBare,hxH⟩ := mem_inter.mp hxS
      obtain ⟨hxJ,_⟩ := mem_filter.mp hxBare
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,fun he => hxU (mem_inter.mp he).2⟩
    have hOutLe := card_le_card hOut
    have hPartU := card_sdiff_add_card_eq_card hSubU
    have hPartA := card_sdiff_add_card_inter ((J.filter (Bare G u)) ∩ H) U
    have hAUSub : ((J.filter (Bare G u)) ∩ H) ∩ U ⊆ A ∩ U := by
      intro x hx
      obtain ⟨hxS,hxU⟩ := mem_inter.mp hx
      have hxBare := (mem_filter.mp (mem_inter.mp hxS).1).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,hxBare⟩,hxU⟩
    have hAU : 4 ≤ (A ∩ U).card := by
      have := card_le_card hAUSub
      change (S \ (J ∩ U)).card + k = S.card at hPartU
      omega
    exact noP_grade_eleven_four_U_neighbors_false hG hNo14 hH hLow hSpokes
      hAlpha hP hp.1 hu hc6 hAU

open Classical in
theorem noP_grade_caps_of_eight_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 8 ≤ (H.filter fun y => spokes G H y = 8).card) :
    (∀ v ∈ H, bareDegree G v ≤ 11) ∧
      (∀ v ∈ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10) :=
  noP_grade_caps_of_eight_spoke_count_ge_seven hG hNo14 hH hLow
    hSpokes hAlpha hP (by omega)

#print axioms noP_grade_caps_of_eight_spoke_count_ge_seven
#print axioms noP_grade_caps_of_eight_eight_spoke_highs

end Erdos151.Order67.ThirteenHighThirteen
