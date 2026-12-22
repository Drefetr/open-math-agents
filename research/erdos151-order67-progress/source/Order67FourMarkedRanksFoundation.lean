import Order67PEmptyNoGradeThirteen
import Order67ThirteenHighThirteenPEmptyBounds
import Order67PEmptyFourNoTwelve
import Order67PEmptyFourNoMixedEleven
import Order67PEmptyFourNoMixedIsolation
import Order67PEmptyFourNoMixedTenSeven
import Order67PEmptyFourIsolatedNoTenSix
import Order67PEmptyFourMaximum
import Order67FiveMarkedRanksFoundation

/-! Bounds used in the four-mark argument at independence twelve and thirteen. -/
namespace Erdos151.Order67.FourMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem bare_grade_ne_thirteen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≠ 13 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := bare_degree_le_independence_number G u
    omega
  · exact ThirteenHighThirteen.noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes ha hP hu

#print axioms bare_grade_ne_thirteen

theorem grade_add_spokes_le_seventeen
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) :
    bareDegree G v + spokes G H v ≤ 17 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := rank_twelve_no_p_high_grade_cap ctx hH ha hP hvH
    have hs := hSpokes v hvH
    omega
  · exact ThirteenHighThirteen.noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes ha hP hvH

#print axioms grade_add_spokes_le_seventeen

theorem four_bare_grade_ne_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≠ 12 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := AfterIsolation.verified_goal ctx hH ha hP (by omega) (by omega)
    have h := (AfterIsolation.four_marks_grade_ten_pure ctx hH ha h (by omega) hv).1
    omega
  · exact ThirteenHighThirteen.noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes ha hP hCount hv

#print axioms four_bare_grade_ne_twelve

theorem four_no_mixed_no_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 11 := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := AfterIsolation.verified_goal ctx hH ha hP (by omega) (by omega)
    have h := (AfterIsolation.four_marks_grade_ten_pure ctx hH ha h (by omega) hu).1
    omega
  · exact ThirteenHighThirteen.noP_four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes ha hP hCount hNoMixed hu

#print axioms four_no_mixed_no_eleven

theorem four_no_mixed_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v) :
    ∀ a ∈ H, spokes G H a = 8 → ∀ v ∈ H, ¬ G.Adj a v := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := AfterIsolation.verified_goal ctx hH ha hP (by omega) (by omega)
    exact fun u hu hu8 => (h.1 u hu hu8).1
  · exact ThirteenHighThirteen.noP_four_no_mixed_isolation hG hNo14 hH hLow hSpokes ha hP hCount hNoMixed

#print axioms four_no_mixed_isolation

theorem four_no_mixed_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) : False := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := AfterIsolation.verified_goal ctx hH ha hP (by omega) (by omega)
    have hh := ((h.2 u hu).2 hb.ge)
    omega
  · exact ThirteenHighThirteen.noP_four_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes ha hP hCount hNoMixed hu hu7 hb

#print axioms four_no_mixed_no_ten_seven

theorem four_isolated_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 10) : False := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have h := AfterIsolation.verified_goal ctx hH ha hP (by omega) (by omega)
    have hh := ((h.2 u hu).2 hb.ge)
    omega
  · exact ThirteenHighThirteen.noP_four_isolated_no_ten_six hG hNo14 hH hLow hSpokes ha hP hCount hNoMixed hu hu6 hb

#print axioms four_isolated_no_ten_six

theorem four_hubs_maximum_equality
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    U ⊆ I ∧ (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 0 ∧
      (∀ y ∉ H, bareContacts G I y ≤ 2) ∧
      (∀ u ∈ H, u ∉ I → bareContacts G (I \ H) u = 0) := by
  rcases hAlpha with ha | ha
  · have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
    have hh := hI.card_le_indepNum
    exfalso
    omega
  · exact ThirteenHighThirteen.noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes ha hP hCount hI hI13

#print axioms four_hubs_maximum_equality

theorem raw_upper_from_grade_bounds
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun y => spokes G H y = 8
    let S := J ∩ H
    let k := (J ∩ U).card
    let B := ∑ x ∈ J, bareDegree G x
    let δ := ∑ x ∈ S, (7 - spokes G H x)
    B + k ≤ 5 * J.card + 5 * S.card + δ ∧
      B + 3 * k ≤ 5 * J.card + 7 * S.card := by
  intro U S k B δ
  have hGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 12 := by
    have hLe := (bare_degree_le_independence_number G x).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
    have hNe := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP (mem_inter.mp hx).2
    omega
  have hS9 (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 + (7 - spokes G H x) := by
    have h17 := grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h8 := (mem_filter.mp hxU).2
      simp only [hxU,if_true]
      omega
    · simp only [hxU,if_false]
      omega
  have hSU : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hIndicator (d : ℕ) : (∑ x ∈ S, (if x ∈ U then d else 0)) = k * d := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul]
  have hHigh := sum_le_sum hS9
  rw [sum_add_distrib,sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHigh
  change (∑ x ∈ S, bareDegree G x) + k * 1 ≤ S.card * 10 + δ at hHigh
  have hHard (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 3 else 0) ≤ 12 := by
    split
    · have hxU : x ∈ U := by assumption
      have hx8 := (mem_filter.mp hxU).2
      have h17 := grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_inter.mp hx).2
      omega
    · simpa using hGrade x hx
  have hHighHard := sum_le_sum hHard
  rw [sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHighHard
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hRaw
  change (∑ x ∈ S, bareDegree G x) + k * 3 ≤ S.card * 12 at hHighHard
  have hRawSoft : B + k ≤ 5 * J.card + 5 * S.card + δ := by omega
  have hRawHard : B + 3 * k ≤ 5 * J.card + 7 * S.card := by omega
  exact ⟨hRawSoft,hRawHard⟩

#print axioms raw_upper_from_grade_bounds
end Erdos151.Order67.FourMarkedRanks
