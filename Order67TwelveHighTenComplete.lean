import Order67TwelveHighTenFiveComplete
import Order67TwelveHighTenSevenSoleClose
import Order67TwelveHighTenSixDegreeNineExit
import Order67TwelveHighTenSixGradeTenComplete
import Order67TwelveHighTenSixLowFinish

/-! The order-67 twelve-high case at ordinary independence ten. -/
namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 10) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  have hHighGrade (v : Fin 67) (hv : v ∈ H) : 6 ≤ bareDegree G v := (mem_filter.mp hv).2
  have hSeven (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 :=
    ten_spokes_le_seven_of_twelve_highs hG hNo14 hAlpha hLow hH12 hv
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 6 :=
    ten_twelve_high_spokes_le_six hG hNo14 hAlpha hLow hH12 hSeven hv
  let c : TwelveHighTen.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow, fun v hv => (hSpokes v hv).trans (by decide)⟩, hH12, hAlpha⟩
  by_cases hSix : ∃ v ∈ H, spokes G H v = 6
  · have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 9 := c.six_grade_le_nine hSpokes hv
    have hGradeEight (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 :=
      c.six_grade_le_eight hHighGrade hSpokes hGrade hSix hv
    have hNoNine (v : Fin 67) (hv : v ∈ H) (hb : bareDegree G v = 9) : False := by
      have := hGradeEight v hv
      omega
    obtain ⟨u, hu, hu6⟩ := hSix
    apply c.six_low_impossible hSpokes hGradeEight hHighGrade _ _ _ _ hu hu6
    · exact fun v hv => c.six_absent_degree_eight_degree_le_ten hHighGrade hSpokes hGrade
        (fun w hw hb => (hNoNine w hw hb).elim) (fun w hw hb => (hNoNine w hw hb).elim) hv
    · intro v hv hb hs
      have hCaps := c.six_absent_eight_ordinary_low_caps hSpokes hGrade
        (fun w hw hb => (hNoNine w hw hb).elim) hv hb
      exact (hCaps.2.2.2.1 hs).le
    · intro v _ hb hs
      have hCap := c.six_ordinary_low_seven_ge_five hGrade hb (by omega)
      omega
    · exact fun _ hv => c.six_ordinary_low_seven_le_nine hSpokes hGrade hv
  · exact c.five_spokes_impossible (fun v hv => by
      have hCap := hSpokes v hv
      have hNe : spokes G H v ≠ 6 := fun h => hSix ⟨v, hv, h⟩
      omega)

theorem transversal_le_53_of_twelve_highs_of_independence_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 10) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_twelve_highs_of_independence_ten hG hHigh hAlpha)

#print axioms transversal_le_53_of_twelve_highs_of_independence_ten

end Erdos151.Order67
