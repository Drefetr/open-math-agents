import Order67ThirteenHighElevenZeroSixSpokeNineSixTwoMore

/-! Three nine-six highs have disjoint old high rows and fixed terminal supports. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_three_nine_six_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hP3 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 3) :
    let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
    let S (u : Fin 67) := bareRow G u ∩ H
    G.IsIndepSet P ∧
      (∀ u ∈ P, Disjoint (S u) P) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (S u) (S v)) ∧
      (∀ u ∈ P, ∀ J : Finset (Fin 67), G.IsIndepSet J →
        OrdinaryEnlargementStep G (bareRow G u) J → J ∩ H = S u ∪ P.erase u) := by
  intro P S
  change P.card = 3 at hP3
  have hTerminal (u : Fin 67) (hu : u ∈ P) (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
      (hStep : OrdinaryEnlargementStep G (bareRow G u) J) : P.erase u ⊆ J ∩ H := by
    obtain ⟨huH,hu9,hu6⟩ := mem_filter.mp hu
    obtain ⟨_,_,_,hLow,_,_⟩ := rank_eleven_six_spoke_nine_six_step_profile
      c hH hAlpha hSp hGrade huH hu9 hu6 hJ hStep
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
      (by omega : 0 < bareContacts G (J \ H) u)
    let T := (J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
    have hT2 : 2 ≤ T.card := rank_eleven_six_spoke_nine_six_step_two_more
      c hH hAlpha hSp hGrade huH hu9 hu6 hJ hStep
    have hSub : T ⊆ P.erase u := by
      intro x hx
      obtain ⟨hxJH,hxType⟩ := mem_filter.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),mem_filter.mpr ⟨hxH,hxType⟩⟩
    have hEq := eq_of_subset_of_card_le hSub (show (P.erase u).card ≤ T.card by
      rw [card_erase_of_mem hu,hP3]; omega)
    exact hEq ▸ (filter_subset _ _ : T ⊆ J ∩ H)
  have hP : G.IsIndepSet P := by
    intro x hx y hy hxy
    have hxP : x ∈ P := hx
    have hyP : y ∈ P := hy
    have hPair : ({x,y} : Finset (Fin 67)) ⊆ P := insert_subset hxP (singleton_subset_iff.mpr hyP)
    have hSize := card_sdiff_of_subset hPair
    rw [hP3,card_pair hxy] at hSize
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (P \ ({x,y} : Finset (Fin 67))).card by omega)
    obtain ⟨huP,huNot⟩ := mem_sdiff.mp hu
    obtain ⟨huH,hu9,hu6⟩ := mem_filter.mp huP
    obtain ⟨J,hJ,_,hStep,_,_,_,_,_⟩ :=
      rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade huH hu9 hu6
    have hKeep := hTerminal u huP J hJ hStep
    have hxJ := (mem_inter.mp (hKeep (mem_erase.mpr ⟨fun h => huNot (h ▸ mem_insert_self _ _),hxP⟩))).1
    have hyJ := (mem_inter.mp (hKeep (mem_erase.mpr ⟨fun h => huNot (h ▸ mem_insert_of_mem (mem_singleton_self _)),hyP⟩))).1
    exact hJ hxJ hyJ hxy
  have hDP (u : Fin 67) (hu : u ∈ P) : Disjoint (S u) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    have hb := (mem_filter.mp (mem_inter.mp hx).1).2
    exact hP hu hxP hb.1.ne hb.1
  refine ⟨hP,hDP,?_,?_⟩
  · intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro x hxU hxV
    obtain ⟨huH,hu9,hu6⟩ := mem_filter.mp hu
    obtain ⟨J,hJ,_,hStep,_,hKeep,_,_,_⟩ :=
      rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade huH hu9 hu6
    have hVJ := (mem_inter.mp (hTerminal u hu J hJ hStep (mem_erase.mpr ⟨huv.symm,hv⟩))).1
    have hb := (mem_filter.mp (mem_inter.mp hxV).1).2
    exact hJ hVJ (hKeep hxU) hb.1.ne hb.1
  · intro u hu J hJ hStep
    obtain ⟨huH,hu9,hu6⟩ := mem_filter.mp hu
    obtain ⟨_,hWidth,hKeep,_,_,_⟩ :=
      rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade huH hu9 hu6 hJ hStep
    have hSub : S u ∪ P.erase u ⊆ J ∩ H :=
      union_subset (fun x hx => mem_inter.mpr ⟨hKeep hx,(mem_inter.mp hx).2⟩)
        (hTerminal u hu J hJ hStep)
    have hS3 : (S u).card = 3 := by
      have h := (bare_row_cut (G := G) (H := H) u).1
      change (S u).card + spokes G H u = bareDegree G u at h
      omega
    have hDis := (hDP u hu).mono_right (erase_subset u P)
    refine (eq_of_subset_of_card_le hSub ?_).symm
    rw [card_union_of_disjoint hDis,hS3,card_erase_of_mem hu,hP3,hWidth]

#print axioms rank_eleven_six_spoke_three_nine_six_support
end Erdos151.Order67
