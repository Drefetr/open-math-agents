import Order67ThirteenHighTwelveEightTenSixP3Exterior
import Order67ThirteenHighTwelveEightTenSixIsolateCrossings
import Order67ThirteenHighTwelveEightTenTerminalExteriorGrade
import Order67ThirteenHighTwelveEightTenEightImpossible

/-! All three six-hub component profiles are impossible in the original graph. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem SixHubPathFrame.p3_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (f : SixHubPathFrame G H 3) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP6 : (eightTenHighs G H).card = 6) : False := by
  obtain ⟨z,hzX,hzResidual,h0,h2⟩ := f.p3_exterior_residual ctx hH hAlpha hP6
  have hzTwo := f.p3_exterior_high_degree_two ctx hH hAlpha hP6 hzX hzResidual h0 h2
  obtain ⟨hzH,hzP⟩ := mem_sdiff.mp hzX
  have hzSp := ctx.spokesCap z hzH
  obtain ⟨hSum,hEq⟩ := bare_row_cut (G := G) (H := H) z
  have hzNot : ¬ (bareDegree G z = 10 ∧ spokes G H z = 8) :=
    fun h => hzP (mem_filter.mpr ⟨hzH,h.2,h.1⟩)
  have hz9 : bareDegree G z ≤ 9 := by omega
  obtain ⟨haH,ha8,ha10⟩ := mem_filter.mp (f.path_family 0)
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha haH ha10 ha8
  have hzJ : z ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h0⟩,hzH⟩)
  have hz8 := rank_twelve_eight_ten_terminal_exterior_nine_eight ctx hH hAlpha haH hJ hJ12 hJ6
    hRet.ge hTot (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzJ,hzH⟩,hzP⟩) hz9
  omega

open Classical in
theorem rank_twelve_eight_ten_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h6 : (eightTenHighs G H).card = 6) : False := by
  obtain ⟨_,size,cycle,e,hTotal,hAdj,hSep,hShape⟩ := rank_twelve_six_ten_eight_component_classification ctx hH hAlpha h6
  rcases hShape with hI | h2 | h3
  · apply six_ten_all_isolates_impossible ctx hH hAlpha h6
    intro x hx
    obtain ⟨⟨c,i⟩,he⟩ := e.surjective ⟨x,hx⟩
    have htype : (size c,cycle c) = (1,false) :=
      List.eq_of_mem_replicate (hI.mem_iff.mp (List.mem_ofFn.mpr ⟨c,rfl⟩))
    have he' := congrArg Subtype.val he
    change (e ⟨c,i⟩).val = x at he'
    rw [← he']
    exact eight_ten_singleton_component_isolated e hSep (congrArg Prod.fst htype) i
  · obtain ⟨f⟩ := six_ten_path_frame_of_profile size cycle e hTotal
      (by decide : 2 ≤ 2) (by decide : 2 ≤ 6) hAdj hSep h2
    exact six_ten_single_edge_impossible ctx hH hAlpha h6 f
  · obtain ⟨f⟩ := six_ten_path_frame_of_profile size cycle e hTotal
      (by decide : 2 ≤ 3) (by decide : 3 ≤ 6) hAdj hSep h3
    exact f.p3_impossible ctx hH hAlpha h6

open Classical in
theorem thirteen_high_rank_twelve_eight_ten_range_zero_or_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let P := eightTenHighs G H
    (∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7) ∧ (P = ∅ ∨ P.card = 7) := by
  intro H P
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow v
  let ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  obtain ⟨hQ,hRange⟩ := thirteen_high_rank_twelve_eight_ten_range_six_or_seven hG hHigh hNo14 hAlpha
  change P = ∅ ∨ P.card = 6 ∨ P.card = 7 at hRange
  refine ⟨hQ,?_⟩
  rcases hRange with h | h | h
  · exact Or.inl h
  · exact (rank_twelve_eight_ten_six_impossible ctx hH hAlpha h).elim
  · exact Or.inr h

#print axioms rank_twelve_eight_ten_six_impossible
#print axioms thirteen_high_rank_twelve_eight_ten_range_zero_or_seven
end Erdos151.Order67.RankTwelveCrossing
