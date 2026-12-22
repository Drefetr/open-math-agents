import Order67ThirteenHighTwelveNoPTenMixedAllPureRound4
import Order67ThirteenHighTwelveNoPLargeConeBudget
/-! Any retained-five terminal with a high bare mate is raw-saturated. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_any_mate_terminal_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvJ : v ∈ J) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ7 : (J ∩ H).card = 7)
    (hRet : bareContacts G (J \ H) u = 5) :
    let U := H.filter (fun x => spokes G H x = 8)
    u ∉ J ∧ (∑ t ∈ J, bareDegree G t) = 88 ∧
      6 ≤ (J ∩ U).card ∧ (J ∩ U).card ≤ 7 ∧
      (∀ t, t ∉ J → t ≠ u → bareContacts G J t ≤ 2) ∧
      (∀ l ∉ H, bareContacts G (J ∩ H) l ≤ 2) := by
  intro U
  have huJ : u ∉ J := fun huJ => hJ huJ hvJ huv.1.ne huv.1
  have hLowCard : (J \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter J H
    omega
  have hAll := rank_twelve_no_p_ten_mixed_all_highs_nine_pure_round4 ctx hH hAlpha hP h10
  have hHighSum : (∑ t ∈ J ∩ H, bareDegree G t) = 63 := by
    calc
      _ = ∑ _t ∈ J ∩ H, (9 : Nat) := sum_congr rfl (fun t ht => (hAll t (mem_inter.mp ht).2).1)
      _ = 63 := by simp [hJ7]
  have hLowSum : (∑ t ∈ J \ H, bareDegree G t) ≤ 25 := by
    have hh := sum_le_sum (s := J \ H) (fun t ht => ctx.lowGrade t (mem_sdiff.mp ht).2)
    simpa [hLowCard] using hh
  have hRawPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawPart
  have hRawUpper : (∑ t ∈ J, bareDegree G t) ≤ 88 := by omega
  have hvF : v ∈ (J ∩ H).filter (Bare G u) := mem_filter.mpr ⟨ mem_inter.mpr ⟨ hvJ,hvH⟩,huv⟩
  have hvPos : 1 ≤ bareContacts G (J ∩ H) u := card_pos.mpr ⟨ v,hvF⟩
  have hSplit := bareContacts_partition (G := G) (I := J) (H := H) u
  have hu6 : 6 ≤ bareContacts G J u := by omega
  let E := univ \ J
  let f : Fin 67 → Nat := fun t => bareContacts G J t - 2
  have huE : u ∈ E := mem_sdiff.mpr ⟨ mem_univ _,huJ⟩
  have hUex : 4 ≤ f u := by dsimp [f]; omega
  have hFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
  change 84 ≤ ∑ t ∈ E, min (bareContacts G J t) 2 at hFloor
  change (∑ t ∈ J, bareDegree G t) = (∑ t ∈ E, min (bareContacts G J t) 2) +
    (∑ t ∈ E, f t) at hRawEq
  have hEx : (∑ t ∈ E, f t) ≤ 4 := by omega
  have hUErase := sum_erase_add E f huE
  have hRest : (∑ t ∈ E.erase u, f t) = 0 := by omega
  have hRaw88 : (∑ t ∈ J, bareDegree G t) = 88 := by omega
  have hNoEx (t : Fin 67) (htJ : t ∉ J) (htu : t ≠ u) : bareContacts G J t ≤ 2 := by
    have htE : t ∈ E.erase u := mem_erase.mpr ⟨ htu,mem_sdiff.mpr ⟨ mem_univ _,htJ⟩⟩
    have hh := single_le_sum (s := E.erase u) (f := f) (fun _ _ => Nat.zero_le _) htE
    rw [hRest] at hh
    dsimp [f] at hh
    omega
  have hU6 : 6 ≤ (J ∩ U).card := by
    have hBudget := rank_twelve_no_p_large_cone_terminal_budget ctx hH hAlpha hP huH hu8 hJ hJ12 hRet
    let delta := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    let Y := (H \ J).erase u
    let shortage := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
    change U.card + 2 + delta + bareRemainingExcess G H J u + (∑ y ∈ Y, shortage y) ≤ 2 * (J ∩ U).card at hBudget
    change U.card = 10 at h10
    omega
  have hU7 : (J ∩ U).card ≤ 7 := by
    have huSub : U ⊆ H := filter_subset _ _
    have hh := card_le_card (inter_subset_inter_left huSub : J ∩ U ⊆ J ∩ H)
    omega
  have hLowCap (l : Fin 67) (hlH : l ∉ H) : bareContacts G (J ∩ H) l ≤ 2 := by
    by_cases hlJ : l ∈ J
    · have hEmpty : (J ∩ H).filter (Bare G l) = ∅ := by
        ext t
        constructor
        · intro ht
          have hlt := (mem_filter.mp ht).2
          exact False.elim (hJ hlJ (mem_inter.mp (mem_filter.mp ht).1).1 hlt.1.ne hlt.1)
        · intro ht; simp at ht
      change ((J ∩ H).filter (Bare G l)).card ≤ 2
      rw [hEmpty]; simp
    · have hlu : l ≠ u := by intro he; subst l; exact hlH huH
      have hh := hNoEx l hlJ hlu
      have hc := card_le_card (filter_subset_filter (Bare G l) (show J ∩ H ⊆ J from inter_subset_left))
      change bareContacts G (J ∩ H) l ≤ bareContacts G J l at hc
      omega
  exact ⟨ huJ,hRaw88,hU6,hU7,hNoEx,hLowCap⟩
#print axioms rank_twelve_no_p_ten_mixed_any_mate_terminal_round4
end Erdos151.Order67
