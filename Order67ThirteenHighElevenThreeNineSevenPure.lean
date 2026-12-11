import Order67ThirteenHighElevenIsolatedBudget
import Order67ThirteenHighElevenRawDeficit
import Order67ThirteenHighElevenLowIndependence

/-! Purity at a (9,7) high in the three-eight-spoke case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_three_eights_nine_seven_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (huH : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7) : ∀ v, G.Adj u v → Bare G u v := by
  intro v huv
  by_contra hNot
  let A := bareRow G u
  let B := insert v A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hvA : v ∉ A := fun h => hNot (mem_filter.mp h).2
  have hB : G.IsIndepSet B := indep_insert_of_misses hA (fun w hw hvw =>
    (mem_filter.mp hw).2.2 ⟨v,huv.symm,hvw⟩)
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hB10 : B.card = 10 := by rw [card_insert_of_notMem hvA,hA9]
  have hAhi : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hBhi : (B ∩ H).card ≤ 3 := by
    have hs : B ∩ H ⊆ insert v (A ∩ H) := by
      intro w hw
      obtain ⟨hwB,hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwB with rfl | hwA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hwA,hwH⟩)
    have hh := (card_le_card hs).trans (card_insert_le v (A ∩ H))
    omega
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hB
  obtain ⟨hN,hLost,_⟩ := enlargement_chain_bounds hChain
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have ht := enlargement_chain_high_count (H := H) hChain
  have hAB : A ⊆ B := subset_insert _ _
  have hKeepBare : 9 ≤ bareContacts G J u + m := by
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hAB)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2,(mem_filter.mp (mem_inter.mp hw).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  let L := A \ H
  have hL7 : L.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  have hKeepLow : 7 ≤ bareContacts G (J \ H) u + m := by
    have hLB : L ⊆ B := sdiff_subset.trans hAB
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hLB)).trans hLost
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro w hw
      obtain ⟨⟨hwA,hwH⟩,hwJ⟩ := (mem_inter.mp hw).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwJ,hwH⟩,(mem_filter.mp hwA).2⟩
    have h := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) u at h
    omega
  have huJ : u ∉ J :=
    TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEx := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
  have hCases : J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h10 | h11
  · have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 11)
      (fun w _ => (bare_degree_le_independence_number G w).trans_eq hAlpha)
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun w hw => c.lowGrade w (mem_sdiff.mp hw).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSum
    have hCards := card_sdiff_add_card_inter J H
    omega
  · have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ huH huJ hEff
    dsimp only at hBudget
    rw [show (H.filter fun y => spokes G H y = 8).card = 3 from hThree,hu7,if_neg (by decide : 7 ≠ 8)] at hBudget
    have hK := card_le_card (inter_subset_right : J ∩ isolates G H ⊆ isolates G H)
    rw [hThree] at hK
    change (J ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 3 at hK
    have hBound := rank_eleven_raw_deficit_cap (I := J) c hH hAlpha
    omega

#print axioms rank_eleven_three_eights_nine_seven_pure
end Erdos151.Order67
