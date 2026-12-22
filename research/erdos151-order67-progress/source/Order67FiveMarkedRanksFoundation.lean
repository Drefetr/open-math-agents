import Order67PEmptyMarkedUBudget
import Order67PEmptyFiveGradeCap
import Order67PEmptyFiveNoMixedTenSeven
import Order67PEmptyFiveIsolatedTenSix
import Order67PEmptyFewHubsMaximum
import Order67PEmptyLowIndependence
import Order67PEmptyFiveNineSevenPure
import Order67ThirteenHighThirteenPEmptyBounds
import Order67ThirteenHighTwelveManyMarksMixedTen
import Order67ThirteenHighTwelveNoPFiveGradeEleven
import Order67ThirteenHighTwelveAfterIsolationVerified

/-! Common graph bounds for the isolated five-mark proof at independence twelve and thirteen. -/
namespace Erdos151.Order67.FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem marked_budget_with_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u +
      (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    exact rank_twelve_no_p_marked_crossing_budget ctx hH ha hP hI huH huI hFloor
  · exact ThirteenHighThirteen.noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes ha hP hI huH huI hFloor

#print axioms marked_budget_with_shortages

theorem five_bare_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≤ 10 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    exact rank_twelve_no_p_five_global_grade_cap ctx hH ha hP hCount v
  · exact ThirteenHighThirteen.noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes ha hP hCount hv

#print axioms five_bare_grade_le_ten

theorem five_no_mixed_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) (hv10 : bareDegree G v = 10) : False := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := ((AfterIsolation.verified_goal ctx hH ha hP (by omega) hCount.le).2 v hv).2 (by omega)
    omega
  · exact ThirteenHighThirteen.noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes ha hP hCount hNoMixed hv hv7 hv10

#print axioms five_no_mixed_no_ten_seven

theorem five_isolated_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) (hb : bareDegree G u = 10) : False := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := ((AfterIsolation.verified_goal ctx hH ha hP (by omega) hCount.le).2 u hu).2 (by omega)
    omega
  · exact ThirteenHighThirteen.noP_five_isolated_no_ten_six hG hNo14 hH hLow hSpokes ha hP hCount hIso hu hu6 hb

#print axioms five_isolated_no_ten_six

theorem few_hubs_maximum_retains_at_most_one
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 1 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := hI.card_le_indepNum
    omega
  · exact ThirteenHighThirteen.noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes ha hP hCount hI hI13 hu huI

#print axioms few_hubs_maximum_retains_at_most_one

theorem eight_spoke_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    exact fun _ _ hx _ hy hxy => rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH ha hP hx hy hxy
  · exact ThirteenHighThirteen.noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes ha hP

#print axioms eight_spoke_low_purity

theorem five_nine_seven_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9) :
    ∀ v, G.Adj u v → Bare G u v := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    exact AfterIsolation.many_marks_nine_high_spokes_pure ctx hH ha
      (AfterIsolation.verified_goal ctx hH ha hP (by omega) hCount.le)
      (SevenSpokes.pointwise_bound ctx hH ha hP hCount.le) hu hu9 (Or.inl ⟨by omega,hu7.ge⟩)
  · exact ThirteenHighThirteen.noP_five_nine_seven_pure hG hNo14 hH hLow hSpokes ha hP hCount hGrade hu hu7 hu9

#print axioms five_nine_seven_pure

theorem eight_spoke_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) (hv8 : spokes G H v = 8) :
    bareDegree G v ≤ 9 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := rank_twelve_no_p_high_grade_cap ctx hH ha hP hvH
    simpa [hv8] using h
  · exact ThirteenHighThirteen.noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes ha hP hvH hv8

#print axioms eight_spoke_grade_le_nine

end Erdos151.Order67.FiveMarkedRanks
