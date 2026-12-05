import Order67ElevenHighElevenEightExit
import Order67ElevenHighElevenNoFourSpokeTen
import Order67ElevenHighElevenNoNineSix
import Order67ElevenHighElevenSevenExit
import Order67ElevenHighElevenSevenGrades
import Order67ElevenHighElevenSevenRows
import Order67ElevenHighElevenTenUnique

/-! The eleven-high order-67 case at ordinary independence eleven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

open Classical in
theorem Context.eleven_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 11) : False := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 := c.eleven_spokes_seven hAlpha hv
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 10 :=
    c.eleven_bare_grade_le_ten_of_spokes_le_seven hAlpha hSpokes hv
  have hSum (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 15 :=
    c.eleven_grade_add_spokes_le_fifteen_of_spokes_le_seven hAlpha hSpokes hv
  have hTenFour (v : Fin 67) (hv : v ∈ H) (hv10 : bareDegree G v = 10) : spokes G H v ≤ 4 :=
    c.eleven_grade_ten_spokes_le_four_of_grade_sum hAlpha hSum hv hv10
  have hTenThree (v : Fin 67) (hv : v ∈ H) (hv10 : bareDegree G v = 10) : spokes G H v ≤ 3 :=
    c.eleven_grade_ten_spokes_le_three_of_grade_sum hAlpha hGrade hSpokes hSum hTenFour hv hv10
  have hTenCount : (H.filter fun v => bareDegree G v = 10).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hvH, hv10⟩ := mem_filter.mp hv
    obtain ⟨hwH, hw10⟩ := mem_filter.mp hw
    exact c.eleven_grade_ten_unique_of_spokes_le_three hAlpha hSpokes hSum hTenThree
      hvH hwH hv10 hw10
  have hThree := c.eleven_at_least_three_seven_spoke_highs hAlpha hSpokes hSum
  have hNoA (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9) : spokes G H v ≠ 6 :=
    fun hv6 => c.eleven_no_grade_nine_six_spokes_of_one_grade_ten hAlpha hSpokes hGrade hSum
      hTenFour hTenCount hThree hv hv9 hv6
  exact c.eleven_impossible_of_final_grade_bounds hAlpha hSpokes hGrade hSum hTenThree
    hTenCount hNoA (c.eleven_seven_spoke_exists hAlpha hSpokes)

#print axioms Context.eleven_impossible

end Erdos151.Order67.ElevenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_eleven_highs_of_independence_eleven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 11) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hLowGrade (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  let c : ElevenHighThirteen.Context G H :=
    ⟨hG, hNo14, hHigh, fun _ hv => (mem_filter.mp hv).2, hLowGrade⟩
  exact c.eleven_impossible hAlpha

theorem transversal_le_53_of_eleven_highs_of_independence_eleven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 11) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_eleven_highs_of_independence_eleven hG hHigh hAlpha)

#print axioms transversal_le_53_of_eleven_highs_of_independence_eleven

end Erdos151.Order67
