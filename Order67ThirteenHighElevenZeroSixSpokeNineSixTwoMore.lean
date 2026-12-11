import Order67ThirteenHighElevenZeroSixSpokeNineSixPureOld
import Order67ThirteenHighElevenZeroSixSpokeNineSixTwoPure

/-! Every nine-six successor selects at least two further nine-six highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_nine_six_step_two_more
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    2 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  let U := J ∩ H
  let A := bareRow G u
  let S := A ∩ H
  let Y := U.filter (fun x => bareDegree G x = 9)
  let P := U.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let N := Y.filter (fun x => spokes G H x ≠ 6)
  let d (x : Fin 67) := 6 - spokes G H x
  by_contra! hn
  change P.card < 2 at hn
  obtain ⟨_,hU5,hKeep,_,hY4,hD⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  have hScore := rank_eleven_six_spoke_nine_six_step_high_sum c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  change U.card = 5 at hU5
  change 44 ≤ ∑ x ∈ U, bareDegree G x at hScore
  change 4 ≤ Y.card at hY4
  change (∑ x ∈ U, d x) ≤ 3 at hD
  have hNU : N ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have hNcost (x : Fin 67) (hx : x ∈ N) : 1 ≤ d x := by
    have hNe := (mem_filter.mp hx).2
    have hs := hSp x (mem_inter.mp (hNU hx)).2
    change 1 ≤ 6 - spokes G H x
    omega
  have hNsum := sum_le_sum (s := N) (f := fun _ => 1) hNcost
  rw [sum_const,smul_eq_mul,mul_one] at hNsum
  have hND := sum_le_sum_of_subset_of_nonneg hNU (f := d) (fun _ _ _ => Nat.zero_le _)
  have hBack : Y.filter (fun x => ¬ spokes G H x ≠ 6) = P := by
    ext x
    simp [Y,P,and_assoc]
  have hSplit := card_filter_add_card_filter_not (s := Y) (fun x => spokes G H x ≠ 6)
  change N.card + (Y.filter (fun x => ¬ spokes G H x ≠ 6)).card = Y.card at hSplit
  rw [hBack] at hSplit
  have hN3 : N.card = 3 := by omega
  have hYexact : Y.card = 4 := by omega
  have hD3 : ∑ x ∈ N, d x = 3 := by omega
  have hSumDiff := sum_sdiff (f := d) hNU
  have hZero : ∑ x ∈ U \ N, d x = 0 := by omega
  have hPure9 (x : Fin 67) (hx : x ∈ U) (hx9 : bareDegree G x = 9) : PureAt G x := by
    have hxH := (mem_inter.mp hx).2
    by_cases h6 : spokes G H x = 6
    · exact rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp
        (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hxH hx9 h6
    have hxN : x ∈ N := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hx9⟩,h6⟩
    have hDel := sum_erase_add N d hxN
    have hEach := sum_le_sum (s := N.erase x) (f := fun _ => 1)
      (fun y hy => hNcost y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hxN,hN3] at hEach
    have hs := hSp x hxH
    change _ + (6 - spokes G H x) = _ at hDel
    exact rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hxH hx9 (by omega)
  have hYU : Y ⊆ U := filter_subset _ _
  have hRY : (U \ Y).card = 1 := by
    have h := card_sdiff_add_card_eq_card hYU
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hRY
  have hzD : z ∈ U \ Y := hz.symm ▸ mem_singleton_self z
  have hzU := (mem_sdiff.mp hzD).1
  have hzH := (mem_inter.mp hzU).2
  have hz9 : bareDegree G z ≠ 9 := fun h => (mem_sdiff.mp hzD).2 (mem_filter.mpr ⟨hzU,h⟩)
  have hzSp : spokes G H z = 6 := by
    have hzN : z ∉ N := fun h => (mem_sdiff.mp hzD).2 (mem_filter.mp h).1
    have h := single_le_sum (s := U \ N) (f := d) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨hzU,hzN⟩)
    have ht := hSp z hzH
    change 6 - spokes G H z ≤ _ at h
    omega
  have hz8 : bareDegree G z = 8 := by
    have hYsum : ∑ x ∈ Y, bareDegree G x = 36 := by
      calc
        _ = ∑ _x ∈ Y, (9 : ℕ) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = _ := by rw [sum_const,smul_eq_mul,hYexact]
    have hs := sum_sdiff (f := bareDegree G) hYU
    rw [hz,sum_singleton,hYsum] at hs
    have ht := hGrade z hzH
    omega
  have hZuniq (x : Fin 67) (hx : x ∈ U) (hn9 : bareDegree G x ≠ 9) : x = z := by
    have hm : x ∈ U \ Y := mem_sdiff.mpr ⟨hx,fun hy => hn9 (mem_filter.mp hy).2⟩
    rwa [hz,mem_singleton] at hm
  have hSA : S ⊆ U := fun x hx => mem_inter.mpr ⟨hKeep hx,(mem_inter.mp hx).2⟩
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  by_cases hzS : z ∈ S
  · have hTrim : (S.erase z).card = 2 := by rw [card_erase_of_mem hzS,hS3]
    obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hTrim
    have hxS : x ∈ S.erase z := hEq.symm ▸ mem_insert_self _ _
    have hyS : y ∈ S.erase z := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hxz := ne_of_mem_erase hxS
    have hyz := ne_of_mem_erase hyS
    have hxU := hSA (mem_of_mem_erase hxS)
    have hyU := hSA (mem_of_mem_erase hyS)
    have hx9 : bareDegree G x = 9 := by by_contra hn; exact hxz (hZuniq x hxU hn)
    have hy9 : bareDegree G y = 9 := by by_contra hn; exact hyz (hZuniq y hyU hn)
    have hOld : S = {x,y,z} := by
      calc
        S = insert z (S.erase z) := (insert_erase hzS).symm
        _ = {x,y,z} := by rw [hEq]; ext w; simp only [mem_insert,mem_singleton]; tauto
    exact rank_eleven_six_spoke_nine_six_no_two_pure_and_eight_six c hH hAlpha hSp hGrade
      hu hu9 hu6 hOld hxy hxz hyz hx9 hy9 (hPure9 x hxU hx9) (hPure9 y hyU hy9) hz8 hzSp
  · have hOld (x : Fin 67) (hx : x ∈ S) : PureAt G x ∧ bareDegree G x = 9 := by
      have hb : bareDegree G x = 9 := by
        by_contra hn
        have he := hZuniq x (hSA hx) hn
        exact hzS (he ▸ hx)
      exact ⟨hPure9 x (hSA hx) hb,hb⟩
    obtain ⟨v,hv,hv6⟩ : ∃ v ∈ S, spokes G H v ≠ 6 := by
      by_contra! hn6
      have hs : S ⊆ P := fun x hx => mem_filter.mpr ⟨hSA hx,(hOld x hx).2,hn6 x hx⟩
      have hC := card_le_card hs
      omega
    have hvN : v ∈ N := mem_filter.mpr ⟨mem_filter.mpr ⟨hSA hv,(hOld v hv).2⟩,hv6⟩
    have hDel := sum_erase_add N d hvN
    have hEach := sum_le_sum (s := N.erase v) (f := fun _ => 1)
      (fun y hy => hNcost y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hvN,hN3] at hEach
    change _ + (6 - spokes G H v) = _ at hDel
    have hs := hSp v (mem_inter.mp hv).2
    have hv5 : spokes G H v = 5 := by omega
    exact rank_eleven_six_spoke_nine_six_not_pure_old_with_nine_five c hH hAlpha hSp hGrade
      hu hu9 hu6 hOld hv hv5

#print axioms rank_eleven_six_spoke_nine_six_step_two_more
end Erdos151.Order67
