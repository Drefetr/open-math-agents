import Order67ThirteenHighTwelveNoPLargeCone
import Order67PEmptyLargeAProfiles
import Order67PEmptyIsolatedFinish

/-! Eight or more ordinarily isolated eight-spoke highs are impossible at rank twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open TwelveHighUpper (eightTenHighs)
open ThirteenHighThirteen (isolated_eight_spoke_marked_cap
  isolated_eight_spoke_near_set_false_with_cap isolated_eight_spoke_contradiction_of_near_exclusion)

open Classical in
theorem rank_twelve_no_p_large_isolated_eight_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hCount : 8 ≤ (H.filter fun y => spokes G H y = 8).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) : False := by
  apply isolated_eight_spoke_contradiction_of_near_exclusion ctx.fourFree ctx.no14 hH
    (by omega : 7 ≤ (H.filter fun y => spokes G H y = 8).card) hIso
  intro u hu hu8 J hJ hSize hWidth hRet
  apply isolated_eight_spoke_near_set_false_with_cap ctx.fourFree ctx.no14
    (hAlpha ▸ (by decide : 12 ≤ 13)) 4 (by decide) (by omega) _ hJ hSize hWidth hRet
  intro I hI huI hr
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let s := (I ∩ X).card
  have hX5 : X.card ≤ 5 := by
    change (H \ U).card ≤ 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH]
    exact Nat.sub_le_sub_left hCount 13
  have hs : s ≤ X.card := card_le_card inter_subset_right
  have hs5 : s ≤ 5 := hs.trans hX5
  have hSmall : (X.card - s) * min 2 s ≤ s + 4 := by
    interval_cases s <;> norm_num <;> omega
  have hb := isolated_eight_spoke_marked_cap hH ctx.spokesCap ctx.lowGrade hI
    (fun x hx hc y hy _ => hIso x hx hc y hy) hu hu8 huI
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * (I ∩ H).card + 2 + (X.card - s) * min 2 s - s at hb
  omega

#print axioms rank_twelve_no_p_large_isolated_eight_spokes_impossible

open Classical in
theorem rank_twelve_no_p_eleven_eight_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 11 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hUH : U ⊆ H := filter_subset _ _
  have hMax := (card_le_card hUH).trans_eq hH
  have hXcard : X.card = 13 - U.card := by
    change (H \ U).card = _
    rw [card_sdiff_of_subset hUH,hH]
  have h8 : 8 ≤ U.card := by change 11 ≤ U.card at hCount; omega
  have hCone {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : G.Adj u v) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ v ∈ J ∧ (J ∩ H).card = 7 ∧
        bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 7 := by
    have hMiss (l : Fin 67) (hl : l ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v l :=
      fun h => (mem_filter.mp hl).2.2 ⟨v,huv.symm,h⟩
    obtain ⟨J,hJ,hJ12,_,hvJ,hJ7,hRet⟩ :=
      rank_twelve_no_p_large_cone_terminal ctx hH hAlpha hP h8 huH hu8 hv hMiss
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
      (by omega : 0 < bareContacts G (J \ H) u)
    have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
    have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hFloor
    change 84 + U.card + bareContacts G (J \ H) u + _ + _ + _ ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hb
    rw [if_pos hu8,hJ12,hRet] at hb
    have hk := card_le_card (show J ∩ U ⊆ J ∩ H from inter_subset_inter_left hUH)
    change 11 ≤ U.card at hCount
    exact ⟨J,hJ,hJ12,hvJ,hJ7,hRet,by omega⟩
  have hNoMixed (u : Fin 67) (hu : u ∈ U) (v : Fin 67) (hv : v ∈ X) : ¬ G.Adj u v := by
    intro h
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hv
    obtain ⟨J,_,_,hvJ,hJ7,_,hK7⟩ := hCone huH hu8 hvH h
    have hEq : J ∩ U = J ∩ H := eq_of_subset_of_card_le (inter_subset_inter_left hUH)
      (by rw [hJ7,hK7])
    exact hvU (mem_inter.mp (hEq.symm ▸ mem_inter.mpr ⟨hvJ,hvH⟩)).2
  have hIso (u : Fin 67) (huH : u ∈ H) (hu8 : spokes G H u = 8) (v : Fin 67) (hvH : v ∈ H) :
      ¬ G.Adj u v := by
    intro h
    have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
    obtain ⟨J,hJ,hJ12,_,hJ7,hRet,hK7⟩ := hCone huH hu8 hvH h
    have hEq : J ∩ U = J ∩ H := eq_of_subset_of_card_le (inter_subset_inter_left hUH)
      (by rw [hJ7,hK7])
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
      (by omega : 0 < bareContacts G (J \ H) u)
    have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
    let Y := (H \ J).erase u
    let q (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
    have hXY : X ⊆ Y := by
      intro x hx
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
      refine mem_erase.mpr ⟨fun he => hxU (he.symm ▸ huU),mem_sdiff.mpr ⟨hxH,?_⟩⟩
      exact fun hxJ => hxU (mem_inter.mp (hEq.symm ▸ mem_inter.mpr ⟨hxJ,hxH⟩)).2
    have hShort (x : Fin 67) (hx : x ∈ X) : q x = 2 := by
      have hEmpty : (J ∩ H).filter (Bare G x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hyJ,hxy⟩ := mem_filter.mp hy
        exact hNoMixed y (mem_inter.mp (hEq.symm ▸ hyJ)).2 x hx hxy.1.symm
      have hZero : bareContacts G (J ∩ H) x = 0 := by
        change ((J ∩ H).filter (Bare G x)).card = 0
        rw [hEmpty,card_empty]
      simp [q,hZero,(mem_sdiff.mp hx).2]
    have hSum := sum_le_sum_of_subset_of_nonneg (f := q) hXY (fun _ _ _ => Nat.zero_le _)
    rw [sum_congr rfl hShort,sum_const,smul_eq_mul,hXcard] at hSum
    have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hFloor
    change 84 + U.card + bareContacts G (J \ H) u + _ + _ + (∑ x ∈ Y, q x) ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hb
    rw [if_pos hu8,hJ12,hRet,hK7] at hb
    omega
  exact rank_twelve_no_p_large_isolated_eight_spokes_impossible ctx hH hAlpha h8 hIso

#print axioms rank_twelve_no_p_eleven_eight_spokes_impossible
end Erdos151.Order67
