import Order67ThirteenHighTwelveNoPAtMostSix
import Order67ThirteenHighTwelveNoPSixMixedExists
import Order67ThirteenHighTwelveNoPSixBareMixedIsolatesAtMostTwoRound4
import Order67ThirteenHighTwelveNoPSixTwoIsolatesMixedImpossibleRound4

/-! Reduce the original rank-twelve eight-spoke count to two mixed profiles. -/
namespace Erdos151.Order67.SixReduction
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open scoped Classical

/-- Exclusion of a bare mixed edge with a fixed number of exceptional marks. -/
def Exclude (e : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)},
    ManyHigh.Context G H → H.card = 13 → G.indepNum = 12 →
    eightTenHighs G H = ∅ →
    (H.filter (fun y => spokes G H y = 8)).card = 6 →
    (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = e →
    ∀ {u v : Fin 67}, u ∈ H → spokes G H u = 8 → v ∈ H → spokes G H v ≠ 8 →
    Bare G u v → False

theorem at_most_five_of_zero_one (hZero : Exclude 0) (hOne : Exclude 1)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun x => spokes G H x = 8)).card ≤ 5 := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow v
  let U := H.filter (fun x => spokes G H x = 8)
  have hTop : U.card ≤ 6 :=
    thirteen_high_rank_twelve_eight_spoke_count_le_six hG hHigh hNo14 hAlpha
  change U.card ≤ 5
  by_contra! hn
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hP : eightTenHighs G H = ∅ :=
    RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha
  have h6 : U.card = 6 := by omega
  obtain ⟨v,hv,u,hu,hvu⟩ := rank_twelve_no_p_six_has_bare_mixed_edge ctx hH hAlpha hP h6
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hvH,hvn⟩ := mem_sdiff.mp hv
  have hv8 : spokes G H v ≠ 8 := fun he => hvn (mem_filter.mpr ⟨hvH,he⟩)
  have huv := flipBare hvu
  let E := H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)
  have he : E.card ≤ 2 :=
    rank_twelve_no_p_six_bare_mixed_isolates_at_most_two_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with e0 | e1 | e2
  · exact hZero ctx hH hAlpha hP h6 e0 huH hu8 hvH hv8 huv
  · exact hOne ctx hH hAlpha hP h6 e1 huH hu8 hvH hv8 huv
  · exact rank_twelve_no_p_six_two_isolates_mixed_impossible_round4
      ctx hH hAlpha hP h6 e2 huH hu8 hvH hv8 huv

#print axioms at_most_five_of_zero_one
end Erdos151.Order67.SixReduction
