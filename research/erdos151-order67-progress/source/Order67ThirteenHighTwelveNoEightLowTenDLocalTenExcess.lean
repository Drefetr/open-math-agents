import Order67ThirteenHighTwelveNoEightLowTenDLowMissesHub

/-! The D local ten has at most two excess beyond the named D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_excess
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) ≤ 8 := by
  let T := I ∩ H
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
  have hWidthEq := (rank_twelve_no_eight_low_ten_d_local_ten_width c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hdH hI hLocal hI10 hWidth hRet hTotal).1
  change T.card = 5 at hWidthEq
  have hTypes := rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hpT : p ∈ T := mem_inter.mpr ⟨hTypes.1, hpH⟩
  have hEach : ∀ x ∈ T.erase p, bareDegree G x = 9 := by
    intro x hx
    exact (hTypes.2 x (mem_of_mem_erase hx) (mem_erase.mp hx).1).1
  have hTsum : (∑ x ∈ T, bareDegree G x) = 46 := by
    have hErase : (T.erase p).card = 4 := by rw [card_erase_of_mem hpT, hWidthEq]
    have hSum : (∑ x ∈ T.erase p, bareDegree G x) = 36 := by
      rw [sum_congr rfl (fun x hx => hEach x hx), sum_const, smul_eq_mul, hErase]
    have hs := sum_erase_add T (fun x => bareDegree G x) hpT
    omega
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_excess
end Erdos151.Order67
