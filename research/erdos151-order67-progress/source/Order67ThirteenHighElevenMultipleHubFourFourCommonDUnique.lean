import Order67ThirteenHighElevenMultipleHubFourFourCommonDRow
import Order67ThirteenHighElevenMultipleHubFourFourCommonDExternal
/-! There is only one common (10,6) spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_four_four_common_D_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s t : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hC5 : ((H.filter (Bare G p)).filter (Bare G q)).card = 5)
    (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q)) (hs10 : bareDegree G s = 10) (hs6 : spokes G H s = 6)
    (ht : t ∈ (H.filter (Bare G p)).filter (Bare G q)) (ht10 : bareDegree G t = 10) (ht6 : spokes G H t = 6) : s = t := by
  by_contra hst
  let A := bareRow G s
  let S := A ∩ H
  let U := S \ ({p,q} : Finset (Fin 67))
  have hsH := (mem_filter.mp (mem_filter.mp hs).1).1
  have hps := (mem_filter.mp (mem_filter.mp hs).1).2
  have hqs := (mem_filter.mp hs).2
  have hpt := (mem_filter.mp (mem_filter.mp ht).1).2
  have hqt := (mem_filter.mp ht).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  have htp : Bare G t p := ⟨hpt.1.symm, fun ⟨z,hzt,hzp⟩ => hpt.2 ⟨z,hzp,hzt⟩⟩
  have htq : Bare G t q := ⟨hqt.1.symm, fun ⟨z,hzt,hzq⟩ => hqt.2 ⟨z,hzq,hzt⟩⟩
  obtain ⟨x,y,hxy,hUxy,hx10,hx6,hy9,hy7⟩ :=
    rank_eleven_four_four_common_D_row_types c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq hsH hs10 hs6 hsp hsq
  change U = {x,y} at hUxy
  have hxU : x ∈ U := by rw [hUxy]; simp
  have hyU : y ∈ U := by rw [hUxy]; simp
  have hxS := (mem_sdiff.mp hxU).1
  have hyS := (mem_sdiff.mp hyU).1
  have hxA := (mem_inter.mp hxS).1
  have hyA := (mem_inter.mp hyS).1
  have hxH := (mem_inter.mp hxS).2
  have hyH := (mem_inter.mp hyS).2
  have hxp : x ≠ p := by intro he; apply (mem_sdiff.mp hxU).2; simp [he]
  have hxq : x ≠ q := by intro he; apply (mem_sdiff.mp hxU).2; simp [he]
  have hyp : y ≠ p := by intro he; apply (mem_sdiff.mp hyU).2; simp [he]
  have hyq : y ≠ q := by intro he; apply (mem_sdiff.mp hyU).2; simp [he]
  have hxSp : x ∉ H.filter (Bare G p) := fun h => hsp.2 ⟨x,(mem_filter.mp hxA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have hxSq : x ∉ H.filter (Bare G q) := fun h => hsq.2 ⟨x,(mem_filter.mp hxA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have hySp : y ∉ H.filter (Bare G p) := fun h => hsp.2 ⟨y,(mem_filter.mp hyA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have hySq : y ∉ H.filter (Bare G q) := fun h => hsq.2 ⟨y,(mem_filter.mp hyA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have htx := rank_eleven_four_four_common_D_sees_external c hH hAlpha hpH hp11 hp4 hqH hq11 hq4 hpq ht ht10 ht6 hC5 hxH hxp hxq hxSp hxSq
  have hty := rank_eleven_four_four_common_D_sees_external c hH hAlpha hpH hp11 hp4 hqH hq11 hq4 hpq ht ht10 ht6 hC5 hyH hyp hyq hySp hySq
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _,hsp⟩
  have hqA : q ∈ A := mem_filter.mpr ⟨mem_univ _,hsq⟩
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have htA : t ∉ A := fun h => hAind hpA h hpt.1.ne hpt.1
  have hFour : ({p,q,x,y} : Finset (Fin 67)) ⊆ A.filter (Bare G t) := by
    simp [insert_subset_iff,hpA,hqA,hxA,hyA,htp,htq,htx,hty]
  have htContact := card_le_card hFour
  have hFourCard : ({p,q,x,y} : Finset (Fin 67)).card = 4 := by
    simp [hpq,hxp,hxq,hyp,hyq,hxy,Ne.symm hxp,Ne.symm hxq,Ne.symm hyp,Ne.symm hyq,Ne.symm hxy]
  rw [hFourCard] at htContact
  change 4 ≤ bareContacts G A t at htContact
  have hS4 : S.card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) s).1
    change S.card + spokes G H s = bareDegree G s at hh
    omega
  have hLow6 : (A \ H).card = 6 := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card + S.card = A.card at hh
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨hpA,hpH⟩
  have hqS : q ∈ S := mem_inter.mpr ⟨hqA,hqH⟩
  have hPairS : ({p,q} : Finset (Fin 67)) ⊆ S := by simp [insert_subset_iff,hpS,hqS]
  have hHighSplit := sum_sdiff (f := bareDegree G) hPairS
  change (∑ z ∈ U, bareDegree G z) + (∑ z ∈ ({p,q} : Finset (Fin 67)), bareDegree G z) = (∑ z ∈ S, bareDegree G z) at hHighSplit
  rw [hUxy] at hHighSplit
  simp [hxy,hpq,hx10,hy9,hp11,hq11] at hHighSplit
  have hLow := sum_le_sum (s := A \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const,smul_eq_mul,hLow6] at hLow
  have hRawSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ z ∈ A \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = (∑ z ∈ A, bareDegree G z) at hRawSplit
  have hUpper : (∑ z ∈ A, bareDegree G z) ≤ 71 := by omega
  have hLocal := rank_eleven_ten_six_with_eleven_neighbor_local c hH hAlpha hpH hp11 hsH hs10 hs6 hsp
  have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLocal hA10
  have hsContact : bareContacts G A s = 10 := by
    have he : A.filter (Bare G s) = A := filter_eq_self.mpr fun z hz => (mem_filter.mp hz).2
    change (A.filter (Bare G s)).card = 10
    rw [he,hA10]
  have hPairOut : ({s,t} : Finset (Fin 67)) ⊆ univ \ A := by simp [insert_subset_iff,hsA,htA]
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun z => bareContacts G A z - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  simp [hst] at hEx
  rw [hsContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ z ∈ A, bareDegree G z) = effective G A +
    ∑ z ∈ univ \ A, (bareContacts G A z - 2) at hRaw
  omega
#print axioms rank_eleven_four_four_common_D_unique
end Erdos151.Order67
