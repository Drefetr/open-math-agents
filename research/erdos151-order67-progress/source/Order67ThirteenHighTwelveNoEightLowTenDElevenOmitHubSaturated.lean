import Order67ThirteenHighTwelveNoEightLowTenDElevenOmitHub

/-! An eleven D probe omitting p is saturated with all excess at D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G d) J 2) (hpJ : p ∉ J)
    (hTotal : 7 ≤ bareContacts G J d) :
    (J ∩ H).card = 6 ∧ bareContacts G J d = 7 ∧
      (∀ x ∉ J, x ≠ d → bareContacts G J x ≤ 2) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := J ∩ H
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
  have hRet := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_retains_five c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hChain hpJ
  have hTypes := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hEach : ∀ x ∈ T, bareDegree G x = 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxp : x ≠ p := fun he => hpJ (he ▸ (mem_inter.mp hx).1)
    by_cases hxA : x ∈ A
    . exact (mem_filter.mp hxA).2.1
    . exact (hTypes x (mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩)).1
  have hHigh : (∑ x ∈ T, bareDegree G x) = 9 * T.card := by
    rw [sum_congr rfl (fun x hx => hEach x hx), sum_const, smul_eq_mul, Nat.mul_comm]
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hdJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) d)
  have hdU : d ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hdJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hdU
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hWidth : T.card ≤ 6 := hRet.1
  have hT6 : T.card = 6 := by omega
  have hAllEx : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 5 := by omega
  have hd7 : bareContacts G J d = 7 := by omega
  refine ⟨hT6, hd7, ?_⟩
  intro x hxJ hxd
  have hxU : x ∈ (univ \ J).erase d := mem_erase.mpr ⟨hxd, mem_sdiff.mpr ⟨mem_univ _, hxJ⟩⟩
  have hSplit := sum_erase_add (univ \ J) (fun z => bareContacts G J z - 2) hdU
  have hxEx := single_le_sum (s := (univ \ J).erase d) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) hxU
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_saturated
end Erdos151.Order67
