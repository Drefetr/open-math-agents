import Order67ThirteenHighElevenOneRawEight

/-! Purity at a grade-ten high with at least three spokes in the two-eight-spoke case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_ten_three_low_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (huH : u ∈ H) (hu10 : bareDegree G u = 10)
    (hu3 : 3 ≤ spokes G H u)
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
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hB11 : B.card = 11 := by rw [card_insert_of_notMem hvA,hA10]
  have hAhi : (A ∩ H).card ≤ 7 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hBhi : (B ∩ H).card ≤ 7 := by
    have he : B ∩ H = A ∩ H := by
      ext x
      simp only [B,mem_inter,mem_insert]
      exact ⟨fun ⟨h,hH⟩ => ⟨h.resolve_left (fun he => hvH (he ▸ hH)),hH⟩,
        fun ⟨h,hH⟩ => ⟨Or.inr h,hH⟩⟩
    rwa [he]
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hB
  obtain ⟨hN,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have ht := enlargement_chain_high_count (H := H) hChain
  have hAB : A ⊆ B := subset_insert _ _
  have hKeepBare : 10 ≤ bareContacts G J u + m := by
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hAB)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2,(mem_filter.mp (mem_inter.mp hw).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  let L := A \ H
  have hL3 : 3 ≤ L.card := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  have hKeepLow : 3 ≤ bareContacts G (J \ H) u + m := by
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
  let U := isolates G H
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have huU : u ∉ U := fun h => by
    have := rank_eleven_isolated_high_grade_eight hIso h
    omega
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
  have hBound := rank_eleven_one_eight_raw_eight_deficit (J := J) c hH hAlpha hOne hGrade hSp
  have h11 : J.card = 11 := by omega
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
  omega
#print axioms rank_eleven_one_eight_ten_three_low_pure
end Erdos151.Order67
