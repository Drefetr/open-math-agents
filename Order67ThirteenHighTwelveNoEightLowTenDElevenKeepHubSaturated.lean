import Order67ThirteenHighTwelveNoEightLowTenDElevenKeepHubWidth

/-! A retained-hub eleven selects every A and all other D vertices have at most three contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_retained_hub_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 7) (hpJ : p ∈ J)
    (hTotal : 7 ≤ bareContacts G J d) :
    (∀ s ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      3 ≤ bareContacts G (J ∩ H) s) ∧
    (∀ s ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      s ≠ d → bareContacts G J s ≤ 3) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := J ∩ H
  have hdS : d ∈ S := hd
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hA6 : A.card = 6 := hForced.2
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hS6 : S.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hSsub : S ⊆ univ \ J := by
    intro s hs
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
    exact mem_sdiff.mpr ⟨mem_univ _, fun hsJ => (hJ hpJ hsJ hps.1.ne) hps.1⟩
  have hT7 : T.card = 7 := rank_twelve_no_eight_low_ten_d_eleven_retained_hub_width c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hWidth hpJ hTotal
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ, hpH⟩
  have hTA : T.erase p ⊆ A := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxT).2
    have hxp := (mem_erase.mp hx).1
    by_contra hxA
    have hxS : x ∈ S := mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
    exact (mem_sdiff.mp (hSsub hxS)).2 (mem_inter.mp hxT).1
  have hErase6 : (T.erase p).card = 6 := by rw [card_erase_of_mem hpT, hT7]
  have hTAeq : T.erase p = A := eq_of_subset_of_card_le hTA (by omega)
  have hAinT : A ⊆ T := by rw [← hTAeq]; exact erase_subset _ _
  have hThree : ∀ s ∈ S, 3 ≤ bareContacts G T s := by
    intro s hs
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
    have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z, hsz, hpz⟩ => hps.2 ⟨z, hpz, hsz⟩⟩
    have hA2 : bareContacts G A s = 2 := (rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 s hs).2.2
    have hpNot : p ∉ A.filter (Bare G s) := by
      intro hx
      have hp9 := (mem_filter.mp (mem_filter.mp hx).1).2.1
      omega
    have hSub : insert p (A.filter (Bare G s)) ⊆ T.filter (Bare G s) := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | hx
      . exact mem_filter.mpr ⟨hpT, hsp⟩
      . exact mem_filter.mpr ⟨hAinT (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have hc := card_le_card hSub
    rw [card_insert_of_notMem hpNot] at hc
    change bareContacts G A s + 1 ≤ bareContacts G T s at hc
    omega
  have hHigh : (∑ x ∈ T, bareDegree G x) = 64 := by
    have hSumA : (∑ x ∈ A, bareDegree G x) = 54 := by
      rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2.1), sum_const, smul_eq_mul, hA6]
    have hs := sum_erase_add T (fun x => bareDegree G x) hpT
    rw [hTAeq, hSumA, hp10] at hs
    omega
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hCap : (∑ s ∈ univ \ J, (bareContacts G J s - 2)) ≤ 10 := by omega
  have hExS := sum_le_sum_of_subset_of_nonneg (s := S) (t := univ \ J)
    (f := fun s => bareContacts G J s - 2) hSsub (by intros; omega)
  have hEach : ∀ s ∈ S, 1 ≤ bareContacts G J s - 2 := by
    intro s hs
    have hm : bareContacts G T s ≤ bareContacts G J s := card_le_card (filter_subset_filter (Bare G s) inter_subset_left)
    have ht := hThree s hs
    omega
  refine ⟨hThree, ?_⟩
  intro q hqS hqd
  have hqSd : q ∈ S.erase d := mem_erase.mpr ⟨hqd, hqS⟩
  have hRest : ((S.erase d).erase q).card = 4 := by
    rw [card_erase_of_mem hqSd, card_erase_of_mem hdS, hS6]
  have hRestSum := sum_le_sum (s := (S.erase d).erase q) (fun s hs => hEach s (mem_of_mem_erase (mem_of_mem_erase hs)))
  rw [sum_const, smul_eq_mul, hRest] at hRestSum
  have hSplitD := sum_erase_add S (fun s => bareContacts G J s - 2) hdS
  have hSplitQ := sum_erase_add (S.erase d) (fun s => bareContacts G J s - 2) hqSd
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_retained_hub_saturated
end Erdos151.Order67
