import Order67ThirteenHighTwelveNoEightLowTenDLocalTenRemainingExcess

/-! Under two high contacts at every other D, local-ten saturation gives four private lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_private_of_high_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d e : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (he : e ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hed : e ≠ d)
    (hTwin : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G e) =
      (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G d))
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d)
    (hOther : ∀ s ∈ ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p).erase d,
      2 ≤ bareContacts G (I ∩ H) s) :
    4 ≤ (lowTenDPrivate G H ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) p d).card := by
  let S := (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p
  let O := S.erase d
  let L := (I \ H).filter (Bare G d)
  let Bad := L.filter (fun x => 0 < bareContacts G O x)
  have hO : e ∈ O := mem_erase.mpr ⟨hed, he⟩
  have hL5 : L.card = 5 := (rank_twelve_no_eight_low_ten_d_local_ten_width c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 (mem_sdiff.mp (mem_erase.mp hd).2).1 hI hLocal hI10 hWidth hRet hTotal).2
  have hTwinC := rank_twelve_no_eight_low_ten_d_local_ten_twin_contacts c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd he hTwin hI hLocal hI10 hWidth hRet hTotal
  have hpI := (rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal).1
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hOomit : O ⊆ univ \ I := by
    intro s hs
    have hsS := (mem_erase.mp hs).2
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hsS)).1).2
    exact mem_sdiff.mpr ⟨mem_univ _, fun hsI => (hI hpI hsI hps.1.ne) hps.1⟩
  have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) d)
  have hCap := rank_twelve_no_eight_low_ten_d_local_ten_excess c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hExSub : O ⊆ (univ \ I).erase d := by
    intro s hs
    exact mem_erase.mpr ⟨(mem_erase.mp hs).1, hOomit hs⟩
  have hSumBound := sum_le_sum_of_subset_of_nonneg (s := O) (t := (univ \ I).erase d)
    (f := fun x => bareContacts G I x - 2) hExSub (by intros; omega)
  have hSplit := sum_erase_add (univ \ I) (fun x => bareContacts G I x - 2)
    (mem_sdiff.mpr ⟨mem_univ _, hdI⟩)
  have hSumCap : (∑ s ∈ O, (bareContacts G I s - 2)) ≤ 2 := by omega
  have hEach : ∀ s ∈ O, bareContacts G L s ≤ bareContacts G I s - 2 := by
    intro s hs
    have hp := bareContacts_partition (G := G) (I := I) (H := H) s
    have hm : bareContacts G L s ≤ bareContacts G (I \ H) s :=
      card_le_card (filter_subset_filter (Bare G s) (filter_subset _ _))
    have ho := hOther s hs
    omega
  have hExtra : bareContacts G L e + 1 ≤ bareContacts G I e - 2 := by
    have hp := bareContacts_partition (G := G) (I := I) (H := H) e
    have hm : bareContacts G L e ≤ bareContacts G (I \ H) e :=
      card_le_card (filter_subset_filter (Bare G e) (filter_subset _ _))
    omega
  have hOtherSum := sum_le_sum (s := O.erase e) (fun s hs => hEach s (mem_of_mem_erase hs))
  have hSplitL := sum_erase_add O (fun s => bareContacts G L s) hO
  have hSplitEx := sum_erase_add O (fun s => bareContacts G I s - 2) hO
  have hCross : (∑ s ∈ O, bareContacts G L s) ≤ 1 := by omega
  have hBad : Bad.card ≤ 1 := by
    have hb : Bad.card ≤ ∑ x ∈ L, bareContacts G O x := by
      have hs : (∑ x ∈ L, if 0 < bareContacts G O x then 1 else 0) ≤
          ∑ x ∈ L, bareContacts G O x := by
        apply sum_le_sum
        intro x hx
        split <;> omega
      have heq : (∑ x ∈ L, if 0 < bareContacts G O x then 1 else 0) = Bad.card := by
        rw [← sum_filter]; simp [Bad]
      omega
    rw [← sum_bareContacts_comm O L] at hb
    omega
  have hGoodSub : L \ Bad ⊆ lowTenDPrivate G H S p d := by
    intro x hx
    have hxL := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    have hx := mem_filter.mp hxL
    have hdx := hx.2
    have hxLow := (mem_sdiff.mp hx.1).2
    have hNoO : bareContacts G O x = 0 := by
      by_contra hn
      apply hxNot
      exact mem_filter.mpr ⟨hxL, by omega⟩
    apply mem_filter.mpr
    refine ⟨by simp [lows, hxLow], hdx, ?_, ?_⟩
    . exact rank_twelve_no_eight_low_ten_d_low_misses_hub c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 hd hdx
    . intro s hs hsd hsx
      have hsO : s ∈ O := mem_erase.mpr ⟨hsd, hs⟩
      have hxPos : 0 < bareContacts G O x := by
        apply card_pos.mpr
        exact ⟨s, mem_filter.mpr ⟨hsO, ⟨hsx.1.symm, fun ⟨z, hxz, hsz⟩ => hsx.2 ⟨z, hsz, hxz⟩⟩⟩⟩
      omega
  have hGood := card_le_card hGoodSub
  change 4 ≤ (lowTenDPrivate G H S p d).card
  have hPart := card_sdiff_add_card_inter L Bad
  have hBadSub : Bad ⊆ L := filter_subset _ _
  rw [inter_eq_right.mpr hBadSub] at hPart
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_private_of_high_contacts
end Erdos151.Order67
