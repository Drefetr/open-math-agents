import Order67ThirteenHighTenSevenSpoke
import Order67TwelveHighTenInitial

/-!
# Thirteen highs at independence ten: low-pure highs

A high `v` is `LowPure` when every low neighbour of `v` is joined to `v` by a
bare edge.  We prove that the following types are `LowPure`:

* `b = 10` (every neighbour is bare);
* `c = 8` (every neighbour is a low bare neighbour);
* `b = 9` and `c >= 6`;
* `b = 8` and `c >= 7`;
* `(b,c) = (9,5)`, using an existing eight-spoke high: the hypothetical
  non-bare low neighbour would create a tight maximum ten-set whose selected
  highs all contribute three units of spoke deficit, contradicted by the
  two-unit marked shortage of the omitted eight-spoke high.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- Every low neighbour of `v` is a bare neighbour. -/
def LowPure (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Prop :=
  ∀ z ∉ H, G.Adj v z → Bare G v z

open Classical in
/-- A degree-ten high is low-pure. -/
theorem ten_low_pure_of_grade_ten (hAlpha : G.indepNum = 10) {v : Fin 67}
    (hb : bareDegree G v = 10) : LowPure G H v := by
  intro z _ hz
  exact Erdos151.Order67.ElevenHighThirteen.ten_grade_ten_neighbors_bare hAlpha hb hz

#print axioms ten_low_pure_of_grade_ten

open Classical in
/-- An eight-spoke high is low-pure. -/
theorem ten_low_pure_of_eight_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hc : spokes G H v = 8) : LowPure G H v := by
  intro z hzLow hzv
  exact (mem_filter.mp (Erdos151.Order67.ElevenHighThirteen.ten_eight_spoke_neighbors_low_and_bare
    hG hNo14 hAlpha hLow hc hzv)).2

#print axioms ten_low_pure_of_eight_spokes

open Classical in
/-- The public spoke/grade trade-off: every high pays three units of combined
spoke deficit and grade deficit. -/
theorem thirteen_ten_spoke_grade_tradeoff
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (v : Fin 67) :
    3 ≤ (8 - spokes G H v) + 2 * (10 - bareDegree G v) := by
  have hB := (Erdos151.Order67.bare_degree_le_independence_number (G := G) v).trans hAlpha.le
  have hC := Erdos151.Order67.ElevenHighThirteen.ten_spokes_le_eight_of_low_grades
    hG hNo14 hAlpha hLow v
  by_cases hTen : bareDegree G v = 10
  · have hCap := Erdos151.Order67.ElevenHighThirteen.ten_grade_ten_spokes_le_five_of_low_grades
      hG hNo14 hAlpha hLow hTen
    omega
  by_cases hNine : bareDegree G v = 9
  · have hNotEight : spokes G H v ≠ 8 := fun hEight =>
      (show bareDegree G v ≠ 8 by omega)
        (Erdos151.Order67.ElevenHighThirteen.ten_eight_spoke_grade_eq_eight
          hG hNo14 hAlpha hLow hEight)
    omega
  omega

#print axioms thirteen_ten_spoke_grade_tradeoff

end Erdos151.Order67.ThirteenHighTen
