import Order67ThirteenHighTwelveEightTenAtLeastSix
import Order67ThirteenHighTwelveEightTenNineImpossible
import Order67LowBareConcentration

/-! Original-graph bounds for the eight-spoke ten and seven-spoke eleven types. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem thirteen_high_rank_twelve_eight_ten_range
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let P := eightTenHighs G H
    (∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7) ∧
    (P = ∅ ∨ 6 ≤ P.card ∧ P.card ≤ 8) := by
  intro H P
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow v
  let ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  refine ⟨fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc,?_⟩
  rcases P.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · refine Or.inr ⟨rank_twelve_eight_ten_count_ge_six_of_nonempty ctx hH hAlpha h,?_⟩
    have hUp := rank_twelve_eight_ten_count_le_nine ctx hH hAlpha
    have hNe : P.card ≠ 9 := rank_twelve_eight_ten_nine_impossible ctx hH hAlpha
    change P.card ≤ 9 at hUp
    omega

#print axioms thirteen_high_rank_twelve_eight_ten_range
end Erdos151.Order67
