import Order67ThirteenHighElevenZeroUniqueFourHasTriple
import Order67ThirteenHighElevenZeroUniqueThreeExteriorNoR

/-! At a three-spoke grade-eleven hub, a nine-seven spoke cannot coexist with a grade-ten spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_zero_unique_three_old_A_no_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (ha : a ∈ H.filter (Bare G p)) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) : False := by
  obtain ⟨haH,hpa⟩ := mem_filter.mp ha
  have hap : Bare G a p := ⟨hpa.1.symm,fun ⟨x,hxa,hxp⟩ => hpa.2 ⟨x,hxp,hxa⟩⟩
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 ha9 ha7 hUnique
  obtain ⟨hLoc,hpJ,hU3,hSub,_,hDef⟩ :=
    rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
      c hH hAlpha hZero haH ha9 ha7 hpH hp11 (by omega) hap hUnique hJ hStep
  let U := (J ∩ H).erase p
  change U.card = 3 at hU3
  change (∑ x ∈ U, (7 - spokes G H x)) ≤ spokes G H p at hDef
  obtain ⟨_,hFull,hIndW⟩ := rank_eleven_zero_unique_three_old_ten_full_exterior
    c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10
  have hEach : ∀ x ∈ U, 3 * bareDegree G x ≤ 27 + (7 - spokes G H x) := by
    intro x hx
    have hxW := hSub hx
    obtain ⟨hxH,hxout⟩ := mem_sdiff.mp hxW
    have hxp : x ≠ p := fun h => hxout (h ▸ mem_insert_self _ _)
    have hb := hUnique x hxH hxp
    by_cases he : bareDegree G x = 10
    · have h6 := rank_eleven_zero_unique_hub_independent_exterior_no_D
        c hH hAlpha hZero hpH hp11 hUnique hIndW hxW he
      have h5 := rank_eleven_zero_unique_three_old_ten_no_exterior_R
        c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10 hxW he
      have hGrade := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
      omega
    · omega
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 28 := by
    have h := sum_le_sum hEach
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hU3] at h
    omega
  have hpT : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
  have hCards := card_erase_of_mem hpT
  change U.card = _ at hCards
  have hA9 := (TwelveHighUpper.bare_row_card a).trans ha9
  have hJ10 : J.card = 10 := hStep.size.trans (by rw [hA9])
  have hParts := card_sdiff_add_card_inter J H
  have hJ6 : (J \ H).card = 6 := by omega
  have hHigh := sum_erase_add (J ∩ H) (bareDegree G) hpT
  change (∑ x ∈ U, bareDegree G x) + bareDegree G p = _ at hHigh
  have hLo := sum_le_sum (s := J \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hJ6] at hLo
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 69 := by omega
  have hLost := hStep.lost
  have hRet := card_sdiff_add_card_inter (bareRow G a) J
  have hSubA : bareRow G a ∩ J ⊆ J.filter (Bare G a) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hAContacts := card_le_card hSubA
  change _ ≤ bareContacts G J a at hAContacts
  have hAC : 8 ≤ bareContacts G J a := by omega
  have haJ : a ∉ J := by
    intro haJ
    have hpos : 0 < (J.filter (Bare G a)).card := by change 0 < bareContacts G J a; omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    have hb := (mem_filter.mp hx).2
    exact hJ haJ (mem_filter.mp hx).1 hb.1.ne hb.1
  have hps := (mem_filter.mp hs).2
  have hsJ : s ∉ J := fun h => hJ hpJ h hps.1.ne hps.1
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hUContact : insert p U ⊆ J.filter (Bare G s) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hpJ,hsp⟩
    · have hxJ : x ∈ J := (mem_inter.mp (mem_of_mem_erase hx)).1
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp (hFull (hSub hx))).2⟩
  have hpU : p ∉ U := notMem_erase _ _
  have hCount := card_le_card hUContact
  rw [card_insert_of_notMem hpU,hU3] at hCount
  change 4 ≤ bareContacts G J s at hCount
  have has : a ≠ s := fun h => by rw [h,hs10] at ha9; omega
  have hPair : ({a,s} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,haJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hsJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using has),sum_singleton] at hEx
  have hEff := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  change 63 ≤ effective G J at hEff
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  omega

#print axioms rank_eleven_zero_unique_three_old_A_no_old_ten
end Erdos151.Order67
