import Order67PEmptySixIsolatedGradeTenRemaining

/-! Purity of degree-ten highs with at least four spokes and six isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_isolated_grade_ten_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : 4 ≤ spokes G H u)
    {v : Fin 67} (huv : G.Adj u v) : Bare G u v := by
  by_contra hNonbare
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  let I := insert v A
  let C := A \ H
  have hU6 : U.card = 6 := hCount
  have hA10 : A.card = 10 := (bare_row_card u).trans hu10
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hI : G.IsIndepSet I := indep_insert_of_misses (bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hI11 : I.card = 11 := by change (insert v A).card = 11; rw [card_insert_of_notMem hvA,hA10]
  have hIsoA (x : Fin 67) (hx : x ∈ I) : x ∉ U := by
    intro hxU
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    rcases mem_insert.mp hx with rfl | hx
    · exact hIso x hxH hx8 u hu huv.symm
    · exact hIso x hxH hx8 u hu (mem_filter.mp hx).2.1.symm
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hu8 : spokes G H u ≠ 8 := fun he => by
    have hZero : A ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hIso u hu he x (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2.1
    rw [hZero,card_empty,he,hu10] at hCut
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  change EnlargementChain I J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let S := J ∩ H
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hR : spokes G H u ≤ r + m := by
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = spokes G H u := by change (A \ H).card = _; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J ((sdiff_subset : C ⊆ A).trans (subset_insert _ _)))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < r by omega)
  have hUnew : J ∩ U ⊆ J \ I := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun hh => hIsoA x hh (mem_inter.mp hx).2⟩
  have hK : k ≤ (J \ I).card := card_le_card hUnew
  have hMark := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP
    hIso hJ hu huJ
  change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + _ at hMark
  rw [hU6,if_neg hu8] at hMark
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    omega

#print axioms noP_six_isolated_grade_ten_pure
end Erdos151.Order67.ThirteenHighThirteen
