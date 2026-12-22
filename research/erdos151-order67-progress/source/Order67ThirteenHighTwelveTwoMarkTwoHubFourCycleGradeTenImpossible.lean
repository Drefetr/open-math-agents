import Order67ThirteenHighTwelveTwoMarkTenRootShapeProfile
import Order67ThirteenHighTwelveTwoMarkTenRootSixSelectedNine
import Order67ThirteenHighTwelveTwoMarkTwoHubShapeFivePrivate
import Order67ThirteenHighTwelveTwoMarkTwoHubShapeCycleAllNine
import Order67ThirteenHighTwelveTwoMarkDegreeTwoSpokeBounds
import Order67ThirteenHighTwelveTwoMarkTenRootSaturatedEndpointImpossible
import Order67ThirteenHighTwelveFourHighsTwoEdges

/-! Original-graph exclusion of a grade-ten hub in the two-hub/four-cycle shape. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (exists_endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_four_cycle_grade_ten_impossible
    {G : SimpleGraph (Fin 67)} {H D C M : Finset (Fin 67)} {x y a b c d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hx10 : bareDegree G x = 10) (hxy : x ≠ y)
    (hShape : H = ((({x,y} : Finset (Fin 67)) ∪ D) ∪ C) ∪ M)
    (hD5 : D.card = 5) (hC4 : C.card = 4) (hM2 : M.card = 2)
    (hAD : Disjoint ({x,y} : Finset (Fin 67)) D) (hAC : Disjoint ({x,y} : Finset (Fin 67)) C)
    (hAM : Disjoint ({x,y} : Finset (Fin 67)) M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hAcap : ∀ z ∈ ({x,y} : Finset (Fin 67)), bareDegree G z ≤ 10)
    (hMIso : ∀ z ∈ M, (bareRow G z ∩ H).card = 0)
    (hHighA : ∀ z ∈ ({x,y} : Finset (Fin 67)), (bareRow G z ∩ H).card = 5)
    (hMarks : (H.filter fun z => spokes G H z = 8) = M)
    (hCross : ∀ u ∈ ({x,y} : Finset (Fin 67)), ∀ z ∈ D, Bare G u z)
    (hTwo : ∀ z ∈ D ∪ C, (bareRow G z ∩ H).card = 2)
    (hCold : ∀ z ∈ C, bareRow G z ∩ H ⊆ C)
    (hC : C = {a,b,c,d}) (hab : Bare G a b) (hbc : Bare G b c)
    (hcd : Bare G c d) (hda : Bare G d a) : False := by
  have hCPair : C = ({a,b} : Finset (Fin 67)) ∪ {c,d} := by
    rw [hC]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  have hCind := four_highs_two_bare_edges_independence_at_most_two hCPair hab hcd
  let A : Finset (Fin 67) := {x,y}
  have hA2 : A.card = 2 := by simp [A,hxy]
  have hxH : x ∈ H := by rw [hShape]; simp
  have hyH : y ∈ H := by rw [hShape]; simp
  have hDH : D ⊆ H := by
    intro z hz
    rw [hShape]
    simp [hz]
  have hCH : C ⊆ H := by
    intro z hz
    rw [hShape]
    simp [hz]
  have hxA : x ∈ A := by simp [A]
  have hDrow : D ⊆ bareRow G x := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,hCross x hxA z hz⟩
  have hx5 : spokes G H x = 5 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    have hh := hHighA x hxA
    omega
  have hSpA (z : Fin 67) (hz : z ∈ A) : spokes G H z ≤ 5 :=
    high_five_grade_ten_at_most_five_spokes (hHighA z hz) (hAcap z hz)
  have hMcap (z : Fin 67) (hz : z ∈ M) : bareDegree G z ≤ 8 := by
    have hzF : z ∈ H.filter (fun w => spokes G H w = 8) := by rw [hMarks]; exact hz
    have hz8 : spokes G H z = 8 := (mem_filter.mp hzF).2
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    have hi := hMIso z hz
    omega
  have hDcap (z : Fin 67) (hz : z ∈ D) : bareDegree G z ≤ 9 := by
    have hnot : spokes G H z ≠ 8 := by
      intro hz8
      have hzM : z ∈ M := hMarks ▸ (mem_filter.mpr ⟨hDH hz,hz8⟩)
      exact (Finset.disjoint_left.mp hDM) hz hzM
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    have ht := hTwo z (mem_union_left _ hz)
    have hs := ctx.spokesCap z (hDH hz)
    omega
  have hCcap (z : Fin 67) (hz : z ∈ C) : bareDegree G z ≤ 9 := by
    have hnot : spokes G H z ≠ 8 := by
      intro hz8
      have hzM : z ∈ M := hMarks ▸ (mem_filter.mpr ⟨hCH hz,hz8⟩)
      exact (Finset.disjoint_left.mp hCM) hz hzM
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    have ht := hTwo z (mem_union_right _ hz)
    have hs := ctx.spokesCap z (hCH hz)
    omega
  obtain ⟨e⟩ := exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  have hyA : y ∈ A := by simp [A]
  have hCrossY : ∀ z ∈ D, Bare G y z := hCross y hyA
  obtain ⟨hn,hw,hDsel,hCsel,hMsel,hEx,hRaw,hSplit⟩ :=
    two_hub_shape_ten_root_terminal_profile ctx ha e hxH hyH hx5 hx10 hxy hShape
      hD5 hDrow hDH (by omega) hDC hDM hCM hCind hDcap hCcap hMcap hCrossY
  let S := e.J ∩ H
  let SD := S ∩ D
  let E := S ∩ C
  let SM := S ∩ M
  change S = (SD ∪ E) ∪ SM at hSplit
  change SD.card = 5 at hDsel
  change E.card = 2 at hCsel
  change SM.card = 2 at hMsel
  have hDeq : SD = D := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hMeq : SM = M := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hS : S = (D ∪ E) ∪ M := by simpa [hDeq,hMeq] using hSplit
  have hEsub : E ⊆ C := inter_subset_right
  have hDE : Disjoint D E := hDC.mono_right hEsub
  have hEM : Disjoint E M := hCM.mono_left hEsub
  have hPE : Disjoint (D ∪ E) M := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    rcases mem_union.mp hz with hd | he
    · exact (Finset.disjoint_left.mp hDM) hd hm
    · exact (Finset.disjoint_left.mp hEM) he hm
  have hP7 : (D ∪ E).card = 7 := by rw [card_union_of_disjoint hDE,hD5,hCsel]
  have hPcap (z : Fin 67) (hz : z ∈ D ∪ E) : bareDegree G z ≤ 9 := by
    rcases mem_union.mp hz with hd | he
    · exact hDcap z hd
    · exact hCcap z (hEsub he)
  have hSix := width_nine_raw_ninety_three_six_grade_nines ctx e hn hw hS hPE hP7 hM2 hPcap hMcap hRaw
  have hSplitNine := two_parts_six_grade_nines hDE hD5 hCsel hSix
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (E.filter fun z => bareDegree G z = 9).card)
  have hvE := (mem_filter.mp hv).1
  have hv9 := (mem_filter.mp hv).2
  have hCOne : ∃ z ∈ C, bareDegree G z = 9 := ⟨v,hEsub hvE,hv9⟩
  have hCsp (z : Fin 67) (hz : z ∈ C) (hz9 : bareDegree G z = 9) : spokes G H z = 7 :=
    (degree_two_high_spoke_bounds (hTwo z (mem_union_right _ hz))).2 hz9
  have hCAll := two_hub_shape_cycle_all_nine ctx ha hShape hA2 (by omega) hM2 hAC hAM hDC hDM hCM
    hCind hAcap hDcap hCcap hMcap hCross hCH hCsp hCold hC hab hbc hcd hda hCOne
  have hPrivate (z : Fin 67) (hz : z ∈ D ∪ C) (hz9 : bareDegree G z = 9) :
      5 ≤ (highBarePrivateFiber G H z).card := by
    have hzH : z ∈ H := by
      rcases mem_union.mp hz with hd | hc
      · exact hDH hd
      · exact hCH hc
    have hzA : z ∉ A := by
      intro hzA
      rcases mem_union.mp hz with hd | hc
      · exact (Finset.disjoint_left.mp hAD) hzA hd
      · exact (Finset.disjoint_left.mp hAC) hzA hc
    have hz7 : spokes G H z = 7 := (degree_two_high_spoke_bounds (hTwo z hz)).2 hz9
    exact two_hub_shape_nine_root_five_private ctx hH ha hzH hz7 hz9 hShape hA2 (by omega) hM2 hzA
      hAC hAM hDC hDM hCM hCind hAcap hDcap hCcap hMcap hSpA hMarks hCross
  have hMsp (z : Fin 67) (hz : z ∈ M) : spokes G H z = 8 := by
    have hzF : z ∈ H.filter (fun w => spokes G H w = 8) := by rw [hMarks]; exact hz
    exact (mem_filter.mp hzF).2
  have hE : E = (e.J ∩ H) ∩ C := rfl
  exact two_hub_ten_root_saturated_endpoint_impossible ctx hH e hn hw hRaw hEx hS hDE hDM hEM
    hD5 hCsel hM2 hC4 hCH hE hDcap hCAll hMcap hMsp hTwo hPrivate

#print axioms two_hub_four_cycle_grade_ten_impossible
end Erdos151.Order67.AfterIsolation
