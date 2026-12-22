import Order67ThirteenHighElevenExceptionGlobalHubCount
import Order67ThirteenHighElevenZeroSixSpokeThreeNineSixImpossible

/-! Four (9,6) hubs cannot realize the all-grade-nine / six-spoke branch. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem rank_eleven_exactly_four_nine_six_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 4) :
    False := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hGradeCap : ∀ x ∈ H, bareDegree G x ≤ 9 := fun x hx => (hGrade x hx).le
  have hP4 : P.card = 4 := hHub
  have hPspokeEq : (H.filter (fun x => spokes G H x = 6)).card = 4 := by
    have hEq : H.filter (fun x => spokes G H x = 6) = P := by
      ext x
      simp only [P, mem_filter]
      constructor
      · rintro ⟨hx,hx6⟩
        exact ⟨hx,hGrade x hx,hx6⟩
      · rintro ⟨hx,_,hx6⟩
        exact ⟨hx,hx6⟩
    rw [hEq,hP4]
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [hP4]; omega : 0 < P.card)
  have hpH : p ∈ H := (mem_filter.mp hp).1
  have hp6 : spokes G H p = 6 := (mem_filter.mp hp).2.2
  have hp9 : bareDegree G p = 9 := (mem_filter.mp hp).2.1
  obtain ⟨q,hq,hCase,hq3Bound,hq4Bound⟩ :=
    rank_eleven_exception_global_hub_population_lower c hH hAlpha hSp hGrade hpH hp6
  have hq4 : spokes G H q = 4 := by
    rcases hCase with hq3 | hq4
    · have hFive := hq3Bound hq3
      rw [hPspokeEq] at hFive
      omega
    · exact hq4
  obtain ⟨hqOldProfile,hqPNeighbor⟩ :=
    (rank_eleven_exception_served_hub_old_neighbor_profile
      c hH hAlpha hSp hGrade hpH hp6 hq hCase).2 hq4
  obtain ⟨r,hr,hreq,hr6⟩ := hqPNeighbor
  have hBarePR : Bare G p r := (mem_filter.mp (mem_inter.mp hr).1).2
  have hpP : p ∈ P := hp
  have hrP : r ∈ P := mem_filter.mpr ⟨(mem_inter.mp hr).2,hGrade r (mem_inter.mp hr).2,hr6⟩
  have hpr : p ≠ r := by
    intro he
    subst r
    exact G.irrefl hBarePR.1
  have hPminusP : (P.erase p).card = 3 := by
    rw [card_erase_of_mem hpP,hHub]
  have hrErase : r ∈ P.erase p := mem_erase.mpr ⟨Ne.symm hpr,hrP⟩
  have hPminusBoth : ((P.erase p).erase r).card = 2 := by
    rw [card_erase_of_mem hrErase,hPminusP]
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < ((P.erase p).erase r).card)
  have hsP : s ∈ P := (mem_erase.mp (mem_erase.mp hs).2).2
  have hsp : s ≠ p := (mem_erase.mp (mem_erase.mp hs).2).1
  have hsr : s ≠ r := (mem_erase.mp hs).1
  obtain ⟨t,ht,hTCase,hT3Bound,hT4Bound⟩ :=
    rank_eleven_exception_global_hub_population_lower c hH hAlpha hSp hGrade
      (mem_filter.mp hsP).1 (mem_filter.mp hsP).2.2
  have ht4 : spokes G H t = 4 := by
    rcases hTCase with ht3 | ht4
    · have hFive := hT3Bound ht3
      rw [hPspokeEq] at hFive
      omega
    · exact ht4
  obtain ⟨J,hJ,_,_,_,hOld,htJ,_,_,_,hFour⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade (mem_filter.mp hsP).1 (mem_filter.mp hsP).2.2 ht hTCase
  have hsNotJ : s ∉ J := by
    intro hsJ
    have hBare : Bare G s t := (mem_filter.mp (mem_inter.mp ht).1).2
    have hst : s ≠ t := by
      intro he
      subst t
      exact G.irrefl hBare.1
    exact hJ hsJ htJ hst hBare.1
  let T := (J ∩ H).filter (fun x => spokes G H x = 6)
  have hTsize : 3 ≤ T.card := hFour ht4
  have hTsub : T ⊆ P.erase s := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxJH).2
    have hx9 := hGrade x hxH
    have hx6 := (mem_filter.mp hx).2
    have hxne : x ≠ s := by
      intro he
      subst x
      exact hsNotJ (mem_inter.mp hxJH).1
    exact mem_erase.mpr ⟨hxne,mem_filter.mpr ⟨hxH,hx9,hx6⟩⟩
  have hPminusS : (P.erase s).card = 3 := by
    rw [card_erase_of_mem hsP,hHub]
  have hpEraseS : p ∈ P.erase s := mem_erase.mpr ⟨Ne.symm hsp,hpP⟩
  have hrEraseS : r ∈ P.erase s := mem_erase.mpr ⟨Ne.symm hsr,hrP⟩
  have hpT : p ∈ T := by
    by_contra hn
    have hSub : T ⊆ (P.erase s).erase p := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hx),hTsub hx⟩
    have hle := card_le_card hSub
    rw [card_erase_of_mem hpEraseS,hPminusS] at hle
    omega
  have hrT : r ∈ T := by
    by_contra hn
    have hSub : T ⊆ (P.erase s).erase r := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hx),hTsub hx⟩
    have hle := card_le_card hSub
    rw [card_erase_of_mem hrEraseS,hPminusS] at hle
    omega
  have hpJ : p ∈ J := (mem_inter.mp (mem_filter.mp hpT).1).1
  have hrJ : r ∈ J := (mem_inter.mp (mem_filter.mp hrT).1).1
  exact hJ hpJ hrJ hpr hBarePR.1

theorem rank_eleven_all_grade_nine_six_spoke_hubs_at_least_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9) :
    5 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  have hFour := rank_eleven_grade_nine_six_spokes_at_least_four
    c hH hAlpha hSp (fun x hx => (hGrade x hx).le)
  by_contra hn
  have hEq : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 4 := by omega
  exact rank_eleven_exactly_four_nine_six_hubs_impossible c hH hAlpha hSp hGrade hEq

#print axioms rank_eleven_exactly_four_nine_six_hubs_impossible
#print axioms rank_eleven_all_grade_nine_six_spoke_hubs_at_least_five

end Erdos151.Order67
