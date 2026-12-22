import Order67PEmptySixIsolatedTwoCenterFinish
import Order67PEmptySixMixedLowTriple


/-! A nine-grade seven-spoke high is pure under the mixed branch grade cap. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_mixed_nine_seven_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9) :
    ∀ v, G.Adj u v → Bare G u v := by
  intro v huv
  by_contra hNonbare
  let A := bareRow G u
  let I := insert v A
  have hA9 : A.card = 9 := (bare_row_card u).trans hu9
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hI10 : I.card = 10 := by rw [show I = insert v A from rfl,card_insert_of_notMem hvA,hA9]
  have hInd : G.IsIndepSet I := indep_insert_of_misses (bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hIwidth : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert v (A ∩ H) := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
    have hLe := (card_le_card hSub).trans (card_insert_le _ _)
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hInd
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hAllR : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J (subset_insert v A))).trans hLost
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hLe
    omega
  let C := A \ H
  have hC7 : C.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card = 7
    omega
  have hLowR : 7 ≤ bareContacts G (J \ H) u + m := by
    have hPart := card_sdiff_add_card_inter C J
    have hCsub : C ⊆ I := sdiff_subset.trans (subset_insert v A)
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at hLe
    omega
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by omega)
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  have hSsum := sum_le_sum (s := J ∩ H) fun x hx => hGrade x (mem_inter.mp hx).2
  have hLsum := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hSsum hLsum
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hPartJ := card_sdiff_add_card_inter J H
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    omega
  · obtain ⟨x,hx,hx8,y,hy,hy8,hxy⟩ :=
      noP_six_forces_ordinary_mixed_edge hG hNo14 hH hLow hSpokes hAlpha hP hCount
    have hc : bareContacts G (J \ H) u ≤ 1 :=
      noP_six_mixed_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hx hx8 hy hy8 hxy hJ h hu huJ
    omega

#print axioms noP_six_mixed_nine_seven_pure
end Erdos151.Order67.ThirteenHighThirteen
