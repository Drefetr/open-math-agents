import Order67ThirteenHighNineGradeSevenTypes
import Order67ThirteenHighNineGradeEightFiveSpokes
import Order67ThirteenHighNineGradeEightPureAll

/-! Bounds on selected highs in the tight pair-swap configuration. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A grade-eight high at thirteen highs has at most four ordinary low contacts. -/
theorem grade_eight_low_contacts_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {v : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) :
    ordinaryContacts G (lows H) v ≤ 4 := by
  have hc4 : spokes G H v ≤ 4 := by
    by_contra hc
    have hc5 : 5 ≤ spokes G H v := by omega
    exact (grade_eight_impossible_of_five_low_spokes hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hv hv8 hc5).elim
  have hPure := grade_eight_pure_thirteen hG hNo14 hH hAlpha
    hHigh hLow hSpokes hGrade hv hv8
  have hEq : (lows H).filter (G.Adj v) = (lows H).filter (Bare G v) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxL, hxa⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxL, hPure x hxa⟩
    · exact fun hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hCard := congrArg Finset.card hEq
  change ordinaryContacts G (lows H) v = spokes G H v at hCard
  omega

open Classical in
/-- A grade-six high that is bare to another high has at most ten ordinary low contacts. -/
theorem grade_six_low_contacts_le_ten
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu6 : bareDegree G u = 6) (hc : spokes G H u ≤ 5) :
    ordinaryContacts G (lows H) u ≤ 10 := by
  classical
  let E := (lows H).filter (fun v => G.Adj u v ∧ ¬ Bare G u v)
  have hPart := ordinary_low_eq_spokes_add_low_extras (G := G) (H := H) u
  change ordinaryContacts G (lows H) u = spokes G H u + E.card at hPart
  have hE (v : Fin 67) (hv : v ∈ E) : G.Adj u v ∧ ¬ Bare G u v := (mem_filter.mp hv).2
  have hEL : E ⊆ lows H := filter_subset _ _
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact hG _ (hTC.insert (a := u) fun v hv => (hE v (hTE hv)).1)
  by_cases hSmall : spokes G H u ≤ 2
  · have hSum := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
    change ordinaryContacts G (lows H) u + bareDegree G u ≤
      spokes G H u + G.degree u at hSum
    have hDeg : G.degree u ≤ 13 := by
      simpa using hNo14 (G.neighborFinset u)
        (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG u)
    omega
  · have hNoTriple (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) :
        T.card ≤ 2 := by
      by_contra! hBig
      obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      have hRE := hRT.trans hTE
      have hBound := nine_extra_low_extension_cap hG hNo14 hAlpha hLow hGradeAll
        (fun v hv => hE v (hRE hv)) (hRE.trans hEL)
        (hT.mono (coe_subset.mpr hRT)) (by omega)
      omega
    have hE5 := triangleFree_independentTwo_card_le_five hTri hNoTriple
    omega

#print axioms grade_eight_low_contacts_le_four
#print axioms grade_six_low_contacts_le_ten

end Erdos151.Order67.ElevenHighThirteen
