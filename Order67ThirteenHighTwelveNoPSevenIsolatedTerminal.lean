import Order67ThirteenHighTwelveNoPSevenIsolatedSeven
import Order67PEmptyIsolatedFinish

/-! At seven ordinarily isolated marks, a near terminal cannot meet the exterior shortages. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_seven_isolated_local_near_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hSize : 9 ≤ J.card) (hWidth : (J ∩ H).card + 17 ≤ 2 * J.card)
    (hRet : 16 ≤ J.card + bareContacts G (J \ H) u) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let S := J ∩ H
  let T := J ∩ X
  let Y := X \ J
  let k := (J ∩ U).card
  let s := T.card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let hShort := ∑ y ∈ Y, (2 - bareContacts G S y)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hU : U ⊆ H := filter_subset _ _
  have hK6 : k ≤ 6 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem huU,show U.card = 7 from h7] at h
    exact h
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hU,hH,show U.card = 7 from h7]
  have hY := card_sdiff_add_card_inter X J
  rw [inter_comm,hX6] at hY
  change Y.card + s = 6 at hY
  have hS : s + k = S.card := by
    have hT : S \ U = T := by
      ext x
      simp only [S,T,X,mem_inter,mem_sdiff,and_assoc]
    have hK : S ∩ U = J ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
    have h := card_sdiff_add_card_inter S U
    rw [hT,hK] at h
    exact h
  have hBudget := rank_twelve_no_p_isolated_marked_budget_with_shortages ctx hH hAlpha hP hIso hJ huH huJ
  have huY : u ∉ Y := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 huU
  change effective G J + r + δ + (∑ y ∈ Y.erase u, (2 - bareContacts G S y)) ≤ 5 * J.card +
    2 * (13 - U.card) + 3 * k + (if spokes G H u = 8 then 2 else 0) at hBudget
  rw [erase_eq_of_notMem huY,if_pos hu8,show U.card = 7 from h7] at hBudget
  change effective G J + r + δ + hShort ≤ 5 * J.card + 2 * (13 - 7) + 3 * k + 2 at hBudget
  have hCol (y : Fin 67) (hy : y ∈ Y) : bareContacts G S y ≤ s := by
    have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hSub : S.filter (Bare G y) ⊆ T := by
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hyx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      have hxU : x ∉ U := fun h => hIso x hxH (mem_filter.mp h).2 y hyH hyx.1.symm
      exact mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
    exact card_le_card hSub
  have hShortLB : Y.card * (2 - s) ≤ hShort := by
    have h := sum_le_sum (s := Y) (f := fun _ => 2 - s) (fun y hy => Nat.sub_le_sub_left (hCol y hy) 2)
    rwa [sum_const,smul_eq_mul] at h
  have hShort0 (hs : s = 0) : 12 ≤ hShort := by rw [hs] at hShortLB; omega
  have hShort1 (hs : s = 1) : 5 ≤ hShort := by rw [hs] at hShortLB; omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  change r + _ = _ at hCross
  have hUpper := rank_twelve_no_p_seven_isolated_deficit_raw_cap (J := J) ctx hH hAlpha hP h7 hIso
  change _ ≤ 5 * J.card + 3 * S.card + δ at hUpper
  change S.card + 17 ≤ 2 * J.card at hWidth
  change 16 ≤ J.card + r at hRet
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with h9 | h10 | h11 | h12
  · have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal h9
    rcases (show s = 0 ∨ s = 1 by omega) with hs | hs
    · have := hShort0 hs; omega
    · have := hShort1 hs; omega
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h10
    rcases (show s = 0 ∨ s = 1 by omega) with hs | hs
    · have := hShort0 hs; omega
    · have := hShort1 hs; omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11
    rcases (show s = 0 ∨ s = 1 by omega) with hs | hs
    · have := hShort0 hs; omega
    · have := hShort1 hs; omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
    rcases (show k = 5 ∨ k = 6 by omega) with hk | hk
    · omega
    · rcases (show s = 0 ∨ s = 1 by omega) with hs | hs
      · have := hShort0 hs; omega
      · have := hShort1 hs; omega

#print axioms rank_twelve_no_p_seven_isolated_local_near_impossible
end Erdos151.Order67
