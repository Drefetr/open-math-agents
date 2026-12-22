import Order67PEmptyFiveIsolatedLowPurity
import Order67PEmptyFiveIsolatedLowCrossing

/-! The remaining isolated five-hub case fails the private-holder count. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_isolated_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hU5 : U.card = 5 := hCount
  have hX8 : X.card = 8 := by
    change (H \ U).card = 8
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU5]
  have hUGrade (x : Fin 67) (hx : x ∈ H) := (noP_five_isolated_low_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx).1
  have hGrade (x : Fin 67) (hx : x ∈ H) := (noP_five_isolated_low_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx).2
  have hCap (x : Fin 67) (hx : x ∈ H) := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
  have hTen (x : Fin 67) (hx : x ∈ X) (hb : bareDegree G x = 10) :
      3 ≤ spokes G H x ∧ spokes G H x ≤ 4 := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hUp := hGrade x hxH hx8
    have hNot5 : spokes G H x ≠ 5 := fun h =>
      noP_five_isolated_no_ten_five hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hxH h hb
    have hSub : H.filter (Bare G x) ⊆ X.erase x := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨hxy.1.ne.symm,mem_sdiff.mpr ⟨hyH,
        fun hyU => hIso y hyH (mem_filter.mp hyU).2 x hxH hxy.1.symm⟩⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hx,hX8] at hh
    change bareContacts G H x ≤ 7 at hh
    obtain ⟨_,he⟩ := bare_row_cut (G := G) (H := H) x
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  apply noP_near_holder_capacity_impossible hG hNo14 huH hu8
  intro I hI hn ht hr
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)

  let S := J ∩ H
  let k := (J ∩ U).card
  let s := (J ∩ X).card
  have hPart : S.card = k + s := by
    have hCut := card_sdiff_add_card_inter S U
    have hEq : S ∩ U = J ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    rw [hEq,hDiff,Nat.add_comm] at hCut
    exact hCut.symm
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change 9 ≤ I.card at hn
  have hKbound : k ≤ 4 := by
    have htU : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card htU
    rw [card_erase_of_mem hu,hU5] at hh
    exact hh
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let r := bareContacts G (J \ H) u
  let C := ∑ y ∈ X \ J, min (bareContacts G S y) 2
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change 16 ≤ J.card + r at hKeep
  have hSmax : S.card + 16 ≤ 2 * J.card := by omega
  have hs8 : s ≤ 8 := (card_le_card (show J ∩ X ⊆ X from inter_subset_right)).trans hX8.le
  have hk4 : k ≤ 4 := by
    have htU : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card htU
    rw [card_erase_of_mem hu,hU5] at hh
    exact hh
  obtain ⟨hCross,hC⟩ := noP_five_isolated_low_crossing_budget hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hGrade hJ huH hu8 huJ
  change effective G J + r + s + d ≤ 5 * J.card + 3 * S.card + 2 + C at hCross
  change C ≤ min ((8 - s) * min 2 s) (s + 2 * d) at hC
  obtain ⟨g5,g3,g2,g1,g01⟩ := five_isolated_crossing_gain hs8 hC
  obtain ⟨hRawD,hRawT,hEqD,hEqT⟩ := noP_five_isolated_low_raw (J := J) hLow hUGrade hGrade hCap
  change _ ≤ 5 * J.card + 3 * S.card + d at hRawD
  change _ ≤ 5 * J.card + 3 * S.card + 2 * s at hRawT
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
  have hMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  have hTerminal : S.card + 16 = 2 * J.card ∧
      ∀ x ∈ J ∩ X, (bareDegree G x = 10) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 6) ∨
        (bareDegree G x = 8 ∧ spokes G H x = 7) := by
    rcases hRank with h | h | h | h | h
    · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
      omega
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
      have hs2 : s = 2 := by omega
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
      have ht6 : S.card = 6 := by omega
      have hs2 : s = 2 := by omega
      refine ⟨by omega,fun x hx => Or.inl (hEqT ?_ x hx)⟩
      change 5 * J.card + 3 * S.card + 2 * s ≤ _
      omega
    · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
      have ht8 : S.card = 8 := by omega
      have hs4 : s = 4 := by omega
      have hc8 : C ≤ 8 := by
        have hh := hC.trans (min_le_left _ _)
        simpa [hs4] using hh
      have hd2 : d = 2 := by omega
      refine ⟨by omega,?_⟩
      intro x hx
      obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
      have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
      have hDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ d at hDef
      have hB := hEqD (by change 5 * J.card + 3 * S.card + d ≤ _; omega) x hxS
      have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      have hSp := hSpokes x hxH
      omega
    · have hh := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
        hCount.le hJ h huH huJ
      change r ≤ 1 at hh
      omega
  refine ⟨by omega,?_⟩
  intro x hx y hy hxy
  obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
  by_cases hxU : x ∈ U
  · exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP x hxH (mem_filter.mp hxU).2 y hy hxy
  have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
  have hxJ : x ∈ J := by
    by_contra h
    have hh : 0 < ((I ∩ H) \ J).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
    omega
  have hh := hTerminal.2 x (mem_inter.mpr ⟨hxJ,hxX⟩)
  apply noP_five_isolated_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hxH hxy
  rcases hh with h | h | ⟨hb,hc⟩
  · exact Or.inl ⟨h,hTen x hxX h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hb,hc,hy⟩)

#print axioms noP_five_isolated_impossible
open Classical in
theorem noP_five_forces_bare_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5) :
    ∃ u ∈ H, ∃ v ∈ H, spokes G H u = 8 ∧ spokes G H v ≠ 8 ∧ Bare G u v := by
  by_contra! h
  have hNoMixed (u : Fin 67) (hu : u ∈ H) (hu8 : spokes G H u = 8)
      (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) : ¬ Bare G u v :=
    fun huv => h u hu v hv hu8 hv8 huv
  have hi := (noP_five_no_mixed_hub_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed).2
  exact noP_five_isolated_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hi

#print axioms noP_five_forces_bare_mixed_edge
end Erdos151.Order67.ThirteenHighThirteen