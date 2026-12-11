import Order67ThirteenHighTwelveNoPMarked

/-! Near an eight-spoke row, many eight-spoke highs force a wide maximum support. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem spoke_deficit_eight_count
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hSp : ∀ x ∈ H, spokes G H x ≤ 8) :
    let U := H.filter fun y => spokes G H y = 8
    spokeDeficit G H I + (I ∩ U).card = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
  intro U
  let S := I ∩ H
  have hParts : (S.filter (· ∈ U)) = I ∩ U := by
    ext x
    simp only [S,U,mem_inter,mem_filter]
    tauto
  have hEq (x : Fin 67) (hx : x ∈ S) :
      (8 - spokes G H x) + (if x ∈ U then 1 else 0) = 1 + (7 - spokes G H x) := by
    have h8 := hSp x (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hc := (mem_filter.mp hxU).2
      simp [hxU,hc]
    · have hc : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨(mem_inter.mp hx).2,h⟩)
      simp only [if_neg hxU,add_zero]
      omega
  have h := sum_congr rfl hEq
  rw [sum_add_distrib,sum_add_distrib,sum_boole,hParts,sum_const,smul_eq_mul,mul_one] at h
  exact h

open Classical in
theorem rank_twelve_no_p_large_eight_spoke_local_raw_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I) (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    (∑ x ∈ I, bareDegree G x) + floor + U.card + bareContacts G (I \ H) u ≤
      10 * I.card + 27 + 5 * (I ∩ H).card + (I ∩ U).card := by
  intro U
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
  change floor + U.card + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7-spokes G H x)) + _ + _ ≤
    5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMark
  rw [if_pos hu8] at hMark
  have hD := spoke_deficit_eight_count (I := I) ctx.spokesCap
  change spokeDeficit G H I + (I ∩ U).card = (I ∩ H).card + ∑ x ∈ I ∩ H, (7-spokes G H x) at hD
  have hB := rank_twelve_no_eight_ten_raw_cap (I := I) ctx hH hAlpha hP
  omega

open Classical in
theorem rank_twelve_no_p_large_cone_maximum_width
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hLarge : 8 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hRet : 5 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 7 ∧ bareContacts G (I \ H) u = 5 := by
  let U := H.filter fun y => spokes G H y = 8
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hCap := rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hI huH hu8 huI hFloor
  change (∑ x ∈ I, bareDegree G x) + 84 + U.card + bareContacts G (I \ H) u ≤
    10 * I.card + 27 + 5 * (I ∩ H).card + (I ∩ U).card at hCap
  have hU : U ⊆ H := filter_subset _ _
  have hk := card_le_card (show I ∩ U ⊆ I ∩ H from inter_subset_inter_left hU)
  have hLeb := card_le_card (filter_subset (Bare G u) (I \ H))
  change bareContacts G (I \ H) u ≤ (I \ H).card at hLeb
  have hSize := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  change 8 ≤ U.card at hLarge
  omega

#print axioms rank_twelve_no_p_large_cone_maximum_width
end Erdos151.Order67
