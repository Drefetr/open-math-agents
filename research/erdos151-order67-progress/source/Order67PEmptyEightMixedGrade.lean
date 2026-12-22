import Order67PEmptyEightTerminals
import Order67PEmptyRawGradeBudget

/-! The grade-ten seven-spoke row at eight eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
private theorem noP_eight_seven_spoke_grade_ne_ten_aux
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 8)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hBranch : (∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y) ∨
      bareRow G u ∩ H.filter (fun x => spokes G H x = 8) = ∅) :
    bareDegree G u ≠ 10 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSL : S.card ≤ 3 + 2 * m := by change (J ∩ H).card ≤ _; omega
  have hR : 7 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC7 : C.card = 7 := by change (A \ H).card = 7; omega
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
  have hAllR : 10 ≤ bareContacts G J u + m := by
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
  have hU8 : U.card = 8 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 8 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_eight_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hRaw
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have := hMark 84 hf
    omega
  · rcases hBranch with ⟨y,hy,hy3⟩ | hEmpty
    · have hCap := noP_eight_no_maximum_retaining_four_of_low_triple
        hG hNo14 hH hLow hSpokes hAlpha hP hCount hy hy3 hJ h hu huJ
      change r ≤ 3 at hCap
      omega
    · have hSub : J ∩ U ⊆ J \ A := by
        intro x hx
        obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
        refine mem_sdiff.mpr ⟨hxJ,?_⟩
        intro hxA
        have he : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
        have hEmpty' : A ∩ U = ∅ := hEmpty
        rw [hEmpty'] at he
        exact notMem_empty x he
      have hK : k ≤ (J \ A).card := card_le_card hSub
      have hf := effective_floor_at_independent_thirteen hNo14 hJ h
      have := hMark 95 hf
      omega

open Classical in
theorem noP_eight_mixed_seven_spoke_grade_ne_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hTriple : ∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≠ 10 :=
  noP_eight_seven_spoke_grade_ne_ten_aux hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hu hu7 (Or.inl hTriple)

#print axioms noP_eight_mixed_seven_spoke_grade_ne_ten

open Classical in
theorem noP_eight_no_mixed_seven_spoke_grade_ne_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hNoMixed : ∀ x ∈ H, spokes G H x = 8 →
      ∀ y ∈ H, spokes G H y ≠ 8 → ¬ G.Adj x y)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≠ 10 := by
  apply noP_eight_seven_spoke_grade_ne_ten_aux hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hu hu7
  right
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvA,hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH,hv8⟩ := mem_filter.mp hvU
  exact hNoMixed v hvH hv8 u hu (by omega) (mem_filter.mp hvA).2.1.symm

#print axioms noP_eight_no_mixed_seven_spoke_grade_ne_ten

open Classical in
theorem noP_seven_or_eight_grade_eleven_row_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hCountUpper : (H.filter (fun y => spokes G H y = 8)).card ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) :
    let U := H.filter fun y => spokes G H y = 8
    U.card ≤ spokes G H u + 3 ∧ (bareRow G u ∩ U).card + 6 = U.card := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hU : 7 ≤ U.card := hCount
  have hUpper : U.card ≤ 8 := hCountUpper
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨_,hNear⟩ := noP_grade_caps_of_eight_spoke_count_ge_seven
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hSp : spokes G H u ≤ 5 := by
    by_contra! h
    have := hNear u hu (by omega)
    omega
  have huX : u ∈ H \ U := mem_sdiff.mpr ⟨hu,fun h => by have := (mem_filter.mp h).2; omega⟩
  have hOutside : (A ∩ H) \ U ⊆ (H \ U).erase u := by
    intro x hx
    obtain ⟨hxAH,hxU⟩ := mem_sdiff.mp hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
    exact mem_erase.mpr ⟨(mem_filter.mp hxA).2.1.ne.symm,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
  have hOut := card_le_card hOutside
  rw [card_erase_of_mem huX,card_sdiff_of_subset hUH,hH] at hOut
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hPart := card_sdiff_add_card_inter (A ∩ H) U
  have hInt : (A ∩ H) ∩ U = A ∩ U := by
    ext x
    simp only [U,mem_filter,mem_inter]
    tauto
  rw [hInt] at hPart
  have hAU : U.card ≤ (A ∩ U).card + 6 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (A ∩ U).card)
  obtain ⟨hvA,hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH,hv8⟩ := mem_filter.mp hvU
  have huv : Bare G u v := (mem_filter.mp hvA).2
  obtain ⟨J,hJ,_,huJ,_,_,_,_,hSlack⟩ :=
    noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hCountUpper
      hvH hv8 hu (fun x hx hux => (mem_filter.mp hx).2.2 ⟨u,huv.1,hux⟩)
  have hJS : J ∩ U ⊆ U \ (A ∩ U) := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hxU,?_⟩
    intro hxA
    have hadj := (mem_filter.mp (mem_inter.mp hxA).1).2.1
    exact hJ huJ hxJ hadj.ne hadj
  have hJSLe := card_le_card hJS
  rw [card_sdiff_of_subset inter_subset_right] at hJSLe
  change (J ∩ U).card ≤ U.card - (A ∩ U).card at hJSLe
  have hDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huJ,hu⟩)
  change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + _ + _ + U.card + 2 ≤ 2 * (J ∩ U).card at hSlack
  change U.card ≤ spokes G H u + 3 ∧ (A ∩ U).card + 6 = U.card
  omega

#print axioms noP_seven_or_eight_grade_eleven_row_counts

open Classical in
theorem noP_eight_grade_eleven_low_and_U_row_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 8)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) :
    spokes G H u = 5 ∧ (bareRow G u ∩ H.filter (fun y => spokes G H y = 8)).card = 2 := by
  obtain ⟨hc,hU⟩ := noP_seven_or_eight_grade_eleven_row_counts
    hG hNo14 hH hLow hSpokes hAlpha hP (by omega) hCount.le hu hb
  have hCap := (noP_grade_caps_of_eight_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).2
  have hSp : spokes G H u ≤ 5 := by
    by_contra! h
    have := hCap u hu (by omega)
    omega
  omega

#print axioms noP_eight_grade_eleven_low_and_U_row_counts

open Classical in
theorem noP_seven_or_eight_bare_grade_ne_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hCountUpper : (H.filter (fun y => spokes G H y = 8)).card ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 11 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  let C := A \ H
  have hU : 7 ≤ U.card := hCount
  have hUpper : U.card ≤ 8 := hCountUpper
  obtain ⟨hc,hAU⟩ := noP_seven_or_eight_grade_eleven_row_counts hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hCountUpper hu hb
  change U.card ≤ spokes G H u + 3 at hc
  have hA11 := (bare_row_card u).trans hb
  have hC : U.card ≤ C.card + 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hPart := card_sdiff_add_card_inter A H
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    change A.card = 11 at hA11
    change U.card ≤ (A \ H).card + 3
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  have hR : U.card ≤ r + m + 3 := by
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hK : k + 6 ≤ U.card + 2 * m := by
    have hSub : J ∩ U ⊆ (A ∩ U) ∪ (J \ A) := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA,hxU⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ,hxA⟩)
    have hLe : k ≤ (A ∩ U).card + (J \ A).card :=
      (card_le_card hSub).trans (card_union_le _ _)
    change (A ∩ U).card + 6 = U.card at hAU
    omega
  change A.card = 11 at hA11
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r ≤ 5 * J.card + 26 + 2 * k := by
    have hEnv := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha
      hP hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + _ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hRanks : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn
  · have := hMark 74 (effective_floor_at_local_eleven hG hNo14 hJ hLocal hn)
    omega
  · have := hMark 84 (effective_floor_at_local_twelve hG hNo14 hJ hLocal hn)
    omega
  · have := hMark 95 (effective_floor_at_independent_thirteen hNo14 hJ hn)
    omega

#print axioms noP_seven_or_eight_bare_grade_ne_eleven

open Classical in
theorem noP_eight_bare_grade_ne_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 11 :=
  noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow hSpokes hAlpha
    hP (by omega) hCount.le hu

#print axioms noP_eight_bare_grade_ne_eleven

open Classical in
theorem noP_eight_mixed_grade_caps
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    (∀ x ∈ H, bareDegree G x ≤ 10) ∧
      (∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9) := by
  obtain ⟨hGrade,_⟩ := noP_grade_caps_of_eight_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  have hMax (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have := noP_eight_bare_grade_ne_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have := hGrade x hx
    omega
  have hTriple := noP_eight_mixed_edge_forces_low_triple hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hu hu8 hv hv8 huv
  refine ⟨hMax,?_⟩
  intro x hx hx7
  by_cases hx8 : spokes G H x = 8
  · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  · have hEq : spokes G H x = 7 := by have := hSpokes x hx; omega
    have := hMax x hx
    have := noP_eight_mixed_seven_spoke_grade_ne_ten hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hTriple hx hEq
    omega

#print axioms noP_eight_mixed_grade_caps

end Erdos151.Order67.ThirteenHighThirteen
