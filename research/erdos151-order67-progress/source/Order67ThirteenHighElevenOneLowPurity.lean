import Order67ThirteenHighElevenOneRawEight

/-! Purity at a (9,6) high in the two-eight-spoke case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_eight_seven_or_nine_five_low_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (huH : u ∈ H)
    (hu : (bareDegree G u = 8 ∧ spokes G H u = 7) ∨
      (bareDegree G u = 9 ∧ spokes G H u = 5))
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    {v : Fin 67} (hvH : v ∉ H) (huv : G.Adj u v) : Bare G u v := by
  by_contra hNot
  let A := bareRow G u
  let B := insert v A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hvA : v ∉ A := fun h => hNot (mem_filter.mp h).2
  have hB : G.IsIndepSet B := indep_insert_of_misses hA (fun w hw hvw =>
    (mem_filter.mp hw).2.2 ⟨v,huv.symm,hvw⟩)
  have hAgrade : A.card = bareDegree G u := TwelveHighUpper.bare_row_card u
  have hBsize : B.card = bareDegree G u + 1 := by rw [card_insert_of_notMem hvA,hAgrade]
  have hAhi := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hAhi
  have hBhi : B ∩ H = A ∩ H := by
    ext x
    simp only [B,mem_inter,mem_insert]
    exact ⟨fun ⟨h,hH⟩ => ⟨h.resolve_left (fun he => hvH (he ▸ hH)),hH⟩,
      fun ⟨h,hH⟩ => ⟨Or.inr h,hH⟩⟩
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hB
  obtain ⟨hN,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have ht := enlargement_chain_high_count (H := H) hChain
  rw [hBhi] at ht
  change J.card = B.card + m at hN
  have hAB : A ⊆ B := subset_insert _ _
  have hKeepBare : bareDegree G u ≤ bareContacts G J u + m := by
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hAB)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2,(mem_filter.mp (mem_inter.mp hw).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  let L := A \ H
  have hLsp : L.card = spokes G H u := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  have hKeepLow : spokes G H u ≤ bareContacts G (J \ H) u + m := by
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
  have hp5 : 5 ≤ spokes G H u := by rcases hu with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  have hB9 : 9 ≤ B.card := by rcases hu with h | h <;> omega
  have huJ : u ∉ J :=
    TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEx := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
  let U := isolates G H
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have huU : u ∉ U := fun h => by
    have hs := (mem_filter.mp h).2
    rcases hu with hh | hh <;> omega
  have hk : (J ∩ U).card ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ B := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,?_⟩
      intro hxB
      rcases mem_insert.mp hxB with h | hxA
      · subst x
        exact hIso v hxU u huH huv.symm
      · exact hIso x hxU u huH (mem_filter.mp hxA).2.1.symm
    exact (card_le_card hSub).trans hGain
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + sevenDeficit G H J + 2 * U.card ≤
    5 * J.card + 26 + 3 * (J ∩ U).card + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 1 from hOne,if_neg huU] at hMark
  obtain ⟨hBound,hDef,hCount⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hGrade hSp
  have hK := (card_le_card (inter_subset_right : J ∩ U ⊆ U)).trans_eq hOne
  let P := (J ∩ H).filter fun x => bareDegree G x = 10
  let k := (J ∩ U).card
  let Braw := ∑ x ∈ J, bareDegree G x
  change Braw + k ≤ 5 * J.card + 4 * (J ∩ H).card + P.card at hBound
  change 2 * P.card ≤ sevenDeficit G H J at hDef
  change k ≤ 1 at hK
  change k ≤ 2 * m at hk
  change P.card + k ≤ (J ∩ H).card at hCount
  change effective G J + bareContacts G (J \ H) u + sevenDeficit G H J + 2 * 1 ≤
    5 * J.card + 26 + 3 * k + 0 at hMark
  change Braw = effective G J + _ at hRaw
  have hEight := rank_eleven_one_eight_raw_eight_deficit (J := J) c hH hAlpha hOne hGrade hSp
  change Braw ≤ 5 * J.card + 3 * (J ∩ H).card + sevenDeficit G H J at hEight
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    rcases hu with h | h <;> obtain ⟨hb,hs⟩ := h <;> omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    rcases hu with h | h <;> obtain ⟨hb,hs⟩ := h <;> omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    rcases hu with h | h <;> obtain ⟨hb,hs⟩ := h <;> omega

#print axioms rank_eleven_one_eight_eight_seven_or_nine_five_low_pure
end Erdos151.Order67
