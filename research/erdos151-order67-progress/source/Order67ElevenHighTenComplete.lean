import Order67ElevenHighTenEightSix
import Order67ElevenHighTenFinalRow
import Order67ElevenHighTenFiveExit
import Order67ElevenHighTenNineFive
import Order67ElevenHighTenSevenSix
import Order67ElevenHighTenSixBounds
import Order67ElevenHighTenSixBranch

/-! The eleven-high order-67 case at ordinary independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

open Classical in
theorem Context.ten_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hAlpha : G.indepNum = 10) : False := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 := c.ten_spokes_at_most_six hAlpha hv
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 9 := c.ten_bare_grade_le_nine hAlpha hv
  have hNoSix (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9) : spokes G H v ≠ 6 :=
    c.ten_no_six_spoke_grade_nine hAlpha hv hv9
  have hOrdNine (v : Fin 67) (_ : v ∈ H) (hv9 : bareDegree G v = 9) : G.degree v ≤ 11 :=
    c.ten_ordinary_degree_le_eleven_of_grade_ge_nine hAlpha hv9.ge
  have hLowEight (v : Fin 67) (hv : v ∈ H) (hv8 : bareDegree G v = 8) :
      ordinaryContacts G (lows H) v ≤ 8 ∧
        (ordinaryContacts G (lows H) v = 8 → spokes G H v = 6 ∧ G.degree v ≤ 10) :=
    c.ten_grade_eight_low_degree_bound hAlpha hSpokes hGrade hNoSix hv hv8
  have hNoFive (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9) : spokes G H v ≠ 5 :=
    c.ten_grade_nine_spokes_ne_five_of_low_degree_bounds hAlpha hSpokes hGrade hNoSix hOrdNine
      (fun _ hw hw9 hw3 =>
        (c.ten_grade_nine_pure_of_three_spokes hAlpha hSpokes hGrade hNoSix hw hw9 hw3).1)
      (fun _ hw hw9 => c.ten_grade_nine_low_degree_bound hAlpha hSpokes hGrade hNoSix hOrdNine hw hw9)
      hLowEight (fun _ hw hw8 => c.ten_lower_grade_low_degree_bound hAlpha hSpokes hGrade hNoSix hw hw8)
      hv hv9
  by_cases hSix : ∃ u ∈ H, spokes G H u = 6
  · obtain ⟨u, hu, hu6⟩ := hSix
    obtain ⟨hEight, W, hW, hW8, hPair⟩ :=
      c.ten_six_spoke_geometry_and_grade_bound hAlpha hSpokes hGrade hNoSix hNoFive hOrdNine hu hu6
    have hNoFiveRow {I : Finset (Fin 67)} {s : Fin 67} (hI : G.IsIndepSet I)
        (hI10 : I.card = 10) (hs : s ∈ H \ I) (hq : 5 ≤ bareContacts G (I \ H) s) : False := by
      have hCap := (c.ten_retained_rows hAlpha hSpokes hGrade hNoSix hI hI10 hs).1
      omega
    have hNoHighFour {I : Finset (Fin 67)} {s : Fin 67} (hI : G.IsIndepSet I)
        (hI10 : I.card = 10) (hs : s ∈ H \ I) (hq : bareContacts G (I \ H) s = 4) :
        bareContacts G (I ∩ H) s = 0 :=
      ((c.ten_retained_rows hAlpha hSpokes hGrade hNoSix hI hI10 hs).2 hq).2
    have hNoEightSix (v : Fin 67) (hv : v ∈ H) (hv8 : bareDegree G v = 8) : spokes G H v ≠ 6 :=
      fun hv6 => c.ten_no_grade_eight_six_spokes_of_grade_le_eight hEight hSpokes hNoFiveRow
        hNoHighFour hv hv8 hv6
    have hSixGrade (v : Fin 67) (hv : v ∈ H) (hv6 : spokes G H v = 6) : bareDegree G v = 6 :=
      c.ten_six_spoke_grade_eq_six_of_grade_eight_no_six_spokes hAlpha hSpokes hEight hNoEightSix hv hv6
    have hLowSeven (v : Fin 67) (hv : v ∈ H) (hv8 : bareDegree G v = 8) :
        ordinaryContacts G (lows H) v ≤ 7 := by
      obtain ⟨hCap, hEq⟩ := hLowEight v hv hv8
      by_contra! h
      exact hNoEightSix v hv hv8 ((hEq (by omega)).1)
    exact c.ten_six_spoke_final_row_impossible hAlpha hSpokes hEight hSixGrade hLowSeven
      hu hu6 hW hW8 hPair
  · have hFive (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 5 := by
      have := hSpokes v hv
      by_contra! h
      exact hSix ⟨v, hv, by omega⟩
    exact c.ten_impossible_of_spokes_le_five hAlpha hFive hGrade hNoFive

#print axioms Context.ten_impossible

end Erdos151.Order67.ElevenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_eleven_highs_of_independence_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 10) :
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
  exact c.ten_impossible hAlpha

theorem transversal_le_53_of_eleven_highs_of_independence_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 11) (hAlpha : G.indepNum = 10) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_eleven_highs_of_independence_ten hG hHigh hAlpha)

#print axioms transversal_le_53_of_eleven_highs_of_independence_ten

end Erdos151.Order67
