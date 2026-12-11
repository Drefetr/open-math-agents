import Order67ThirteenHighTwelveNoPMarked

/-! Original-graph consequences for the eight-spoke vertices used in the seven-mark case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_mark_missing_spokes_clique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    let M := H.filter (fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x)
    ∀ v ∈ M, ∀ w ∈ M, v ≠ w → G.Adj v w := by
  intro C M v hv w hw hn
  have h := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP hu hu8
  obtain ⟨hvH,_,hvC⟩ := mem_filter.mp hv
  obtain ⟨hwH,_,hwC⟩ := mem_filter.mp hw
  exact h (mem_filter.mpr ⟨hvH,hvC⟩) (mem_filter.mpr ⟨hwH,hwC⟩) hn

open Classical in
theorem rank_twelve_seven_mark_bare_high_mate_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (huv : Bare G u v) :
    ∀ w ∈ H, G.Adj u w → w = v := by
  intro w hw huw
  exact (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique
    ctx hH hAlpha hP hu hu8 hv hw huv huw).symm

open Classical in
theorem rank_twelve_seven_mark_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) :
    ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y := by
  intro x _ hx8 y hy hxy
  exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hx8 hy hxy

open Classical in
theorem rank_twelve_seven_mark_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8) :
    bareDegree G x ≤ 9 := by
  have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx
  simpa [hx8] using h

end Erdos151.Order67.ThirteenHighThirteen
