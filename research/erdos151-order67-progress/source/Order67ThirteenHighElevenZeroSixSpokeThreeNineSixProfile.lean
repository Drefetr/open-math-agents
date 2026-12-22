import Order67ThirteenHighElevenZeroSixSpokeThreeNineSixSupport
import Order67ThirteenHighElevenZeroSixSpokeNineSixSaturated

/-! Every terminal in the three-nine-six branch saturates the bare ledger. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_three_nine_six_terminals_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hP3 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 3)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    let S := bareRow G u ∩ H
    (∑ x ∈ S, bareDegree G x) = 26 ∧
      (∑ x ∈ S, (6 - spokes G H x)) = 3 ∧
      ∀ w ∈ (H \ J).erase u, bareContacts G (J ∩ H) w = 2 := by
  intro S
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let V := P.erase u
  let δ (x : Fin 67) := 6 - spokes G H x
  have huP : u ∈ P := mem_filter.mpr ⟨hu,hu9,hu6⟩
  obtain ⟨_,hSP,_,hSupport⟩ := rank_eleven_six_spoke_three_nine_six_support
    c hH hAlpha hSp hGrade hP3
  have hEq : J ∩ H = S ∪ V := hSupport u huP J hJ hStep
  have hDis : Disjoint S V := (hSP u huP).mono_right (erase_subset _ _)
  have hV2 : V.card = 2 := by
    change (P.erase u).card = _
    exact (card_erase_of_mem huP).trans (by rw [show P.card = 3 from hP3])
  have hVgrade : ∑ x ∈ V, bareDegree G x = 18 := by
    calc
      _ = ∑ _x ∈ V, (9 : ℕ) := sum_congr rfl fun _ hx => (mem_filter.mp (mem_of_mem_erase hx)).2.1
      _ = _ := by rw [sum_const,smul_eq_mul,hV2]
  have hVdef : ∑ x ∈ V, δ x = 0 := sum_eq_zero fun x hx => by
    have h := (mem_filter.mp (mem_of_mem_erase hx)).2.2
    change 6 - spokes G H x = 0
    omega
  have hDsum : (∑ x ∈ J ∩ H, δ x) = ∑ x ∈ S, δ x := by rw [hEq,sum_union hDis,hVdef,add_zero]
  have hBsum : (∑ x ∈ J ∩ H, bareDegree G x) = (∑ x ∈ S, bareDegree G x) + 18 := by
    rw [hEq,sum_union hDis,hVgrade]
  obtain ⟨_,_,_,_,_,hD⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  change (∑ x ∈ J ∩ H, δ x) ≤ 3 at hD
  rw [hDsum] at hD
  have hB := rank_eleven_six_spoke_nine_six_step_high_sum c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  rw [hBsum] at hB
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hN (x : Fin 67) (hx : x ∈ S) (hx9 : bareDegree G x = 9) : spokes G H x ≤ 5 := by
    have hxH := (mem_inter.mp hx).2
    have hs := hSp x hxH
    by_contra! hn
    exact disjoint_left.mp (hSP u huP) hx (mem_filter.mpr ⟨hxH,hx9,by omega⟩)
  obtain ⟨z,hz,hz9⟩ : ∃ z ∈ S, bareDegree G z ≠ 9 := by
    by_contra! hn
    have hCost (x : Fin 67) (hx : x ∈ S) : 1 ≤ δ x := by
      have h := hN x hx (hn x hx)
      change 1 ≤ 6 - spokes G H x
      omega
    have hEach (x : Fin 67) (hx : x ∈ S) : spokes G H x = 5 := by
      have hLo := hCost x hx
      change 1 ≤ 6 - spokes G H x at hLo
      have hOthers := sum_le_sum (s := S.erase x) (f := fun _ => 1)
        (fun y hy => hCost y (mem_of_mem_erase hy))
      rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx,hS3] at hOthers
      have h := sum_erase_add S δ hx
      change _ + (6 - spokes G H x) = _ at h
      omega
    have hPure (x : Fin 67) (hx : x ∈ S) : PureAt G x ∧ bareDegree G x = 9 :=
      ⟨rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade
        (mem_inter.mp hx).2 (hn x hx) (hEach x hx),hn x hx⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact rank_eleven_six_spoke_nine_six_not_pure_old_with_nine_five
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hx (hEach x hx)
  have hTrim : (S.erase z).card = 2 := by rw [card_erase_of_mem hz,hS3]
  obtain ⟨x,y,hxy,hEqOld⟩ := card_eq_two.mp hTrim
  have hxE : x ∈ S.erase z := hEqOld.symm ▸ mem_insert_self _ _
  have hyE : y ∈ S.erase z := hEqOld.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxz := ne_of_mem_erase hxE
  have hyz := ne_of_mem_erase hyE
  have hxS := mem_of_mem_erase hxE
  have hyS := mem_of_mem_erase hyE
  have hxH := (mem_inter.mp hxS).2
  have hyH := (mem_inter.mp hyS).2
  have hzH := (mem_inter.mp hz).2
  have hOld : S = {x,y,z} := by
    calc
      _ = insert z (S.erase z) := (insert_erase hz).symm
      _ = _ := by rw [hEqOld]; ext a; simp only [mem_insert,mem_singleton]; tauto
  have hOldB : (∑ a ∈ S, bareDegree G a) =
      bareDegree G x + bareDegree G y + bareDegree G z := by
    rw [hOld,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton]
    omega
  have hOldD : (∑ a ∈ S, δ a) = δ x + δ y + δ z := by
    rw [hOld,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton]
    omega
  have hxUp := hGrade x hxH
  have hyUp := hGrade y hyH
  have hzUp := hGrade z hzH
  have hx9 : bareDegree G x = 9 := by omega
  have hy9 : bareDegree G y = 9 := by omega
  have hz8 : bareDegree G z = 8 := by omega
  have hB26 : (∑ a ∈ S, bareDegree G a) = 26 := by omega
  have hD3 : (∑ a ∈ S, δ a) = 3 := by
    by_contra hn
    have hx := hN x hxS hx9
    have hy := hN y hyS hy9
    have hs := hSp z hzH
    change _ = (6 - spokes G H x) + (6 - spokes G H y) + (6 - spokes G H z) at hOldD
    have hx5 : spokes G H x = 5 := by omega
    have hy5 : spokes G H y = 5 := by omega
    have hz6 : spokes G H z = 6 := by omega
    have hxP := rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hxH hx9 hx5
    have hyP := rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hyH hy9 hy5
    exact rank_eleven_six_spoke_nine_six_no_two_pure_and_eight_six c hH hAlpha hSp hGrade
      hu hu9 hu6 hOld hxy hxz hyz hx9 hy9 hxP hyP hz8 hz6
  exact ⟨hB26,hD3,rank_eleven_six_spoke_nine_six_step_exact_columns
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep (by omega) (hDsum.trans hD3)⟩

#print axioms rank_eleven_six_spoke_three_nine_six_terminals_saturated
end Erdos151.Order67
