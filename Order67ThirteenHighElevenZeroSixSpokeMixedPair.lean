import Order67ThirteenHighElevenZeroSixSpokeEightSixGeometry
import Order67ThirteenHighElevenZeroGradeEightSixSpokes

/-! Every type-(8,6) row has a nonadjacent mixed private pair without type (9,6). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_eight_six_mixed_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv6 : spokes G H v = 6) :
    let A := bareRow G v
    ∃ a ∈ A, ∃ x ∈ H, ∃ y ∉ H, OrdinaryPrivateAt G A a x ∧
      OrdinaryPrivateAt G A a y ∧ ¬ G.Adj x y := by
  intro A
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  let P := (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
  have hP5 : 5 ≤ P.card :=
    (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI.1
      (hI.2.trans hAlpha)).1
  have hPH : P ⊆ H := (filter_subset _ _).trans inter_subset_right
  have hP (x : Fin 67) (hx : x ∈ P) : PureAt G x ∧ bareDegree G x = 8 := by
    obtain ⟨hxI,hx8,hx6⟩ := mem_filter.mp hx
    exact ⟨(rank_eleven_six_spoke_no_nine_six_eight_six_geometry
      c hH hAlpha hSp hGrade hNo (mem_inter.mp hxI).2 hx8 hx6).1,hx8⟩
  obtain ⟨_,hDom,hLow,hTriple⟩ := rank_eleven_six_spoke_no_nine_six_eight_six_geometry
    c hH hAlpha hSp hGrade hNo hv hv8 hv6
  by_contra! hn
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hne : x ≠ y) (hOne : x ∉ H ∨ y ∉ H) : G.Adj x y := by
    by_cases hxH : x ∈ H
    · exact hn a ha x hxH y (hOne.resolve_left (not_not.mpr hxH)) hx hy
    by_cases hyH : y ∈ H
    · exact (hn a ha y hyH x hxH hy hx).symm
    exact hLow a ha x y hx hy hxH hyH hne
  exact ordinary_eight_weighted_ledger_impossible c hH hPH hP5 hP hv8 hv6 hDom
    (ordinary_eight_private_weighted_of_fibers c.fourFree
      ((TwelveHighUpper.bare_row_card v).trans hv8) hPair hTriple)

#print axioms rank_eleven_six_spoke_no_nine_six_eight_six_mixed_pair
end Erdos151.Order67
