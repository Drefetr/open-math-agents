import Order67ThirteenHighElevenUniqueSmallHubMarkedTenLocal
/-! No marked ten-set can omit the hub and the full exterior. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten_no_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hNoW : Disjoint J (H \ insert p (H.filter (Bare G p)))) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  have hTsub : T ⊆ S := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_contra hn
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩
    exact (Finset.disjoint_left.mp hNoW) hxJ hxW
  have hTC : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxS := hTsub hx
    have hxH := (mem_filter.mp hxS).1
    have hxp := (mem_filter.mp hxS).2.1.ne.symm
    have hB := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
    omega
  have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := T) hTC
  have hLo : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ10] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 50 + 4 * T.card := by omega
  have hP : T.card ≤ bareContacts G J p := by
    apply card_le_card
    intro x hx
    have hxS := hTsub hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp hxS).2⟩
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hV : 5 ≤ bareContacts G J v := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hpv : p ≠ v := hvp.1.ne
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hEx
  have hLocal := rank_eleven_unique_small_hub_leaf_ten_local
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 4 at hWidth
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_ten_no_exterior
end Erdos151.Order67
