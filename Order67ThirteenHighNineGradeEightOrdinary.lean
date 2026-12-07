import Order67ThirteenHighNineGradeEightPurity

/-! The ordinary low-degree cap at a grade-eight high with thirteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At thirteen highs a grade-eight high has at most `5 + 3(8-b)` ordinary low neighbours. -/
theorem grade_eight_ordinary_low_cap_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {v : Fin 67} (hv : v ∈ H) :
    ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) := by
  have hMin := hHigh v hv
  have hMax := hGrade v hv
  by_cases hv8 : bareDegree G v = 8
  · have hC5 : spokes G H v ≤ 5 := by
      have hC := hSpokes v hv
      by_contra! hCBig
      exact nine_grade_eight_six_spokes_impossible hG hNo14 hAlpha hLow
        (by omega) hGrade hv hv8 (by omega)
    by_cases hv4 : 4 ≤ spokes G H v
    · have hEq : (lows H).filter (G.Adj v) = (lows H).filter (Bare G v) := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxL, hxAdj⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxL, nine_grade_eight_low_extras_forbidden hG hNo14
            hAlpha hLow hv8 hv4 (Or.inr (mem_sdiff.mp hxL).2) hxAdj⟩
        · exact fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
      have hCard := congrArg Finset.card hEq
      change ordinaryContacts G (lows H) v = spokes G H v at hCard
      omega
    · have hContact := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le
        (G := G) (H := H) v
      change ordinaryContacts G (lows H) v + bareDegree G v ≤
        spokes G H v + G.degree v at hContact
      have := independence_nine_grade_eight_degree_le_ten hG hAlpha hv8
      omega
  · exact nine_ordinary_low_degree_of_grade_six_or_seven_of_grade_le_eight hG hNo14
      hAlpha hLow hGrade hSpokes (by omega)

#print axioms grade_eight_ordinary_low_cap_thirteen

end Erdos151.Order67.ElevenHighThirteen
