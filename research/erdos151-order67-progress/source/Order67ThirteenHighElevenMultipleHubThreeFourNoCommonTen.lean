import Order67ThirteenHighElevenMultipleHubThreeFourCommonTenExternal
import Order67ThirteenHighElevenMultipleHubThreeFourExtraSevenStep
/-! The common-A successor excludes every common grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open Classical in
theorem rank_eleven_three_four_no_common_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s t : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q))
    (hs7 : spokes G H s = 7) (ht : t ∈ (H.filter (Bare G p)).filter (Bare G q))
    (ht10 : bareDegree G t = 10) : False := by
  have hs9 := rank_eleven_common_seven_spoke_grade_nine c hH hAlpha hpH hp11 hqH hpq hs hs7
  have htH := (mem_filter.mp (mem_filter.mp ht).1).1
  have hpt := (mem_filter.mp (mem_filter.mp ht).1).2
  have hqt := (mem_filter.mp ht).2
  have htp : Bare G t p := ⟨hpt.1.symm, fun ⟨z,hzt,hzp⟩ => hpt.2 ⟨z,hzp,hzt⟩⟩
  have htq : Bare G t q := ⟨hqt.1.symm, fun ⟨z,hzt,hzq⟩ => hqt.2 ⟨z,hzq,hzt⟩⟩
  have ht6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha htH ht10
  have htne6 : spokes G H t ≠ 6 := fun he =>
    rank_eleven_three_four_no_common_ten_six c hH hAlpha hpH hp11 hp3 hqH hq11 hq4 hpq htH ht10 he htp htq
  have ht5 : spokes G H t ≤ 5 := by omega
  obtain ⟨J,hJ,hStep,hLocal,hJ10,hJ4,hpJ,hqJ,hExtra⟩ :=
    rank_eleven_three_four_common_A_successor_extras_seven_with_step c hH hAlpha hpH hp11 hp3 hqH hq11 hq4 hpq hs hs7
  let A := bareRow G s
  let T := J ∩ H
  let M := H.filter (fun x => bareDegree G x = 11)
  change T.card = 4 at hJ4
  have hPairM : ({p,q} : Finset (Fin 67)) ⊆ M := by simp [insert_subset_iff,M,hpH,hp11,hqH,hq11]
  have hMpair : M = {p,q} := by
    apply (eq_of_subset_of_card_le hPairM ?_).symm
    change M.card = 2 at hM2
    simp [hpq,hM2]
  have hPoint (x : Fin 67) (hx : x ∈ T) :
      bareDegree G x ≤ 9 + (if x = p then 2 else 0) + (if x = q then 2 else 0) := by
    by_cases hxp : x = p
    · subst x; simp [hpq,hp11]
    · by_cases hxq : x = q
      · subst x; simp [Ne.symm hpq,hq11]
      · have hxH := (mem_inter.mp hx).2
        have hx7 := hExtra x hx hxp hxq
        have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
        have hxne11 : bareDegree G x ≠ 11 := by
          intro he
          have hxM : x ∈ M := mem_filter.mpr ⟨hxH,he⟩
          rw [hMpair] at hxM
          simp [hxp,hxq] at hxM
        have hxne10 : bareDegree G x ≠ 10 := by
          intro he
          have hh := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH he
          omega
        simp [hxp,hxq]
        omega
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hqT : q ∈ T := mem_inter.mpr ⟨hqJ,hqH⟩
  have hHi := sum_le_sum (s := T) hPoint
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  simp [hpT,hqT,hJ4] at hHi
  have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 40 := by omega
  have hLowCard : (J \ H).card = 6 := by
    have hh := card_sdiff_add_card_inter J H
    change (J \ H).card + T.card = J.card at hh
    omega
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLowCard] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = (∑ x ∈ J, bareDegree G x) at hSplit
  have hUpper : (∑ x ∈ J, bareDegree G x) ≤ 70 := by omega
  have hEff := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  change 63 ≤ effective G J at hEff
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card s).trans hs9
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hKeepCard := card_sdiff_add_card_inter A J
  have hKeepSub : A ∩ J ⊆ J.filter (Bare G s) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hsContact := card_le_card hKeepSub
  change (A ∩ J).card ≤ bareContacts G J s at hsContact
  have hsContact8 : 8 ≤ bareContacts G J s := by omega
  have hsJ : s ∉ J := by
    intro he
    obtain ⟨x,hx⟩ := card_pos.mp (by change 0 < bareContacts G J s; omega : 0 < (J.filter (Bare G s)).card)
    exact hJ he (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  have htJ : t ∉ J := fun htJ => hJ hpJ htJ hpt.1.ne hpt.1
  have hst : s ≠ t := by intro he; subst t; omega
  have hTsub : T ⊆ J.filter (Bare G t) := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxp : x = p
    · subst x; exact mem_filter.mpr ⟨hpJ,htp⟩
    · by_cases hxq : x = q
      · subst x; exact mem_filter.mpr ⟨hqJ,htq⟩
      · have hxS : x ∉ H.filter (Bare G p) := by
          intro hxS
          exact hJ hpJ hxJ (Ne.symm hxp) (mem_filter.mp hxS).2.1
        have hxT : x ∉ H.filter (Bare G q) := by
          intro hxT
          exact hJ hqJ hxJ (Ne.symm hxq) (mem_filter.mp hxT).2.1
        have htx := rank_eleven_three_four_common_ten_sees_external c hH hAlpha hpH hp11 hp3 hqH hq11 hq4 hpq ht ht10 ht5 hxH hxp hxq hxS hxT
        exact mem_filter.mpr ⟨hxJ,htx⟩
  have htContact := card_le_card hTsub
  change T.card ≤ bareContacts G J t at htContact
  have hPairOut : ({s,t} : Finset (Fin 67)) ⊆ univ \ J := by simp [insert_subset_iff,hsJ,htJ]
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  simp [hst] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  omega
#print axioms rank_eleven_three_four_no_common_ten
end Erdos151.Order67
