import Order67ThirteenHighTwelveCrossingOriginal
import Order67ThirteenHighTwelveNoEightNoNineSevenFinish

/-! Original-graph classification after the rank-twelve crossing and leaf exclusions. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_original_grade_ten_iff_no_nine_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (∀ t ∈ H, spokes G H t ≤ 7) →
    ((∃ p ∈ H, bareDegree G p = 10) ↔ (∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)) := by
  intro H hSp
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, fun v hv => (hSp v hv).trans (by decide)⟩
  constructor
  · rintro ⟨p, hpH, hp10⟩ v hvH hv9 hv7
    exact rank_twelve_no_eight_a_grade_ten_impossible ctx hH hAlpha hSp hpH hp10 hvH hv9 hv7
  · intro hNoA
    by_contra! hn
    have hB (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 9 := by
      have hCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hv
      have hNot := hn v hv
      omega
    apply rank_twelve_no_eight_grade_nine_or_below_with_no_nine_seven_impossible ctx hH hAlpha hSp hB
    intro v hv hv7
    by_contra! hn
    exact hNoA v hv (by have := hB v hv; omega) hv7

#print axioms rank_twelve_no_eight_original_grade_ten_iff_no_nine_seven
end Erdos151.Order67
