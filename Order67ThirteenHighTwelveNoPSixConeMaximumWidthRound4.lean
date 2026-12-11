import Order67ThirteenHighTwelveNoPSixGradeEarlyRound4
import Order67ThirteenHighTwelveNoPLargeSpokes

/-! A maximum cone terminal at seven marked highs has exactly seven high anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_six_cone_maximum_width_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hR : 5 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 7 ∧ bareContacts G (I \ H) u = 5 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  have hk := card_le_card hTS
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  have hNeed : 87 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hRcap : bareContacts G (I \ H) u ≤ (I \ H).card := card_le_card (filter_subset _ _)
  have hSize := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hSize
  have hS7 : S.card ≤ 7 := by omega
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
  change 84 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 +
    (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_pos hu8,hI12,show U.card = 6 from h6] at hMark
  have hD : δ + 8 ≤ 2 * T.card := by omega
  have hT5 : T.card ≤ 5 := by
    have hSub : T ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => huI (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨huH,hu8⟩),show U.card = 6 from h6] at hh
    exact hh
  have hCap := rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hI huH hu8 huI hFloor
  change (∑ x ∈ I, bareDegree G x) + 84 + U.card + bareContacts G (I \ H) u ≤
    10 * I.card + 27 + 5 * S.card + T.card at hCap
  rw [show U.card = 6 from h6,hI12] at hCap
  have hS : S.card = 7 := by
    by_contra hn
    have hs6 : S.card = 6 := by omega
    have ht5 : T.card = 5 := by omega
    have hE1 : E.card = 1 := by
      change (S \ T).card = 1
      rw [card_sdiff_of_subset hTS,hs6,ht5]
    have hTgrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
      omega
    have hEgrade (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 11 := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hxNot8 : spokes G H x ≠ 8 := by
        intro hh
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hh⟩⟩)
      have hc := ctx.spokesCap x hxH
      have hEach := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ δ at hEach
      have hh := rank_twelve_no_p_six_grade_triple_bound_round4 ctx hH hAlpha hP h6 hxH (by omega)
      omega
    have h1 := sum_le_sum (s := T) hTgrade
    have h2 := sum_le_sum (s := E) hEgrade
    rw [sum_const,smul_eq_mul,ht5] at h1
    rw [sum_const,smul_eq_mul,hE1] at h2
    have hPart := sum_sdiff (f := bareDegree G) hTS
    change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPart
    have hB := ctx.raw_partition_bound I
    change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
    omega
  exact ⟨hS,by omega⟩

#print axioms rank_twelve_no_p_six_cone_maximum_width_round4
end Erdos151.Order67
