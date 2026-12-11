import Order67ThirteenHighTwelveNoEightTenAAdjacentTensThirdMeetsA
import Order67ThirteenHighTwelveNoEightAdjacentTenExtraExclusive
import Order67ThirteenHighTwelveNoEightADeficientNeighborExclusive
import Order67ThirteenHighTwelveNoEightANoTenAndDeficient

/-! At ten A, two bare-adjacent grade-ten highs are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_no_eight_ten_a_adjacent_tens_impossible_oriented
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : Bare G p r)
    (hqOut : q ∈ H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)))
    (hqp : q ≠ p) (hqr : q ≠ r) (hpq : Bare G p q)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := aHighsMeetingGradeTen G H
  have hqH := (mem_sdiff.mp hqOut).1
  have hqNotA := (mem_sdiff.mp hqOut).2
  have hprNe := hpr.1.ne
  obtain ⟨u, huA, huq⟩ := rank_twelve_no_eight_ten_a_adjacent_tens_third_meets_a c hH hAlpha hSpokes
    hA10 hpH hp10 hrH hr10 hpr hqOut hqp hqr hpq hvH hv9 hv7
  have huH := (mem_filter.mp huA).1
  have huType := (mem_filter.mp huA).2
  have hup : u ≠ p := by intro he; subst u; omega
  have hq10 : bareDegree G q ≠ 10 := by
    intro he
    exact rank_twelve_no_eight_ten_a_no_three_grade_ten c hH hAlpha hSpokes hA10
      hpH hp10 hrH hr10 hqH he hprNe (Ne.symm hqp) (Ne.symm hqr) hvH hv9 hv7
  have hqGrade := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hqH
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hPair : ({p,u} : Finset (Fin 67)) ⊆ bareRow G q ∩ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx
    . subst x; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym p q hpq⟩, hpH⟩
    . subst x; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym u q huq⟩, huH⟩
  have hPair2 : ({p,u} : Finset (Fin 67)).card = 2 := by simp [hup, Ne.symm hup]
  have hHigh := card_le_card hPair
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hqCap := hSpokes q hqH
  have hq6 : spokes G H q ≤ 6 := by
    by_contra hn
    have hq7 : spokes G H q = 7 := by omega
    have hq9 : bareDegree G q = 9 := by omega
    exact hqNotA (mem_filter.mpr ⟨hqH, hq9, hq7⟩)
  have huQ : u ∉ Q := by
    intro huQ
    obtain ⟨_, t, htH, ht10, hut⟩ := mem_filter.mp huQ
    have htq : t ≠ q := by intro he; subst t; exact hq10 ht10
    exact rank_twelve_no_eight_a_no_grade_ten_and_deficient_neighbor c hH hAlpha hSpokes
      htH ht10 hqH hq6 htq huH huType.1 huType.2 hut huq
  have hu4 := (rank_twelve_no_eight_a_deficient_neighbor_exclusive c hH hAlpha hSpokes huH huType.1 huType.2).2
    q hqH hq6 huq
  have hQ7 := rank_twelve_no_eight_ten_a_adjacent_tens_seven_a_neighbors c hH hAlpha hSpokes
    hA10 hpH hp10 hrH hr10 hpr hvH hv9 hv7
  have hExtra := rank_twelve_no_eight_adjacent_tens_extra_a_exclusive_budget c hH hAlpha hSpokes
    hpH hp10 hrH hr10 hpr hvH hv9 hv7 huA huQ hu4
  omega

open Classical in
theorem rank_twelve_no_eight_ten_a_adjacent_tens_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : Bare G p r)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  obtain ⟨q, hqOut, hqp, hqr, hpq | hrq⟩ :=
    rank_twelve_no_eight_ten_a_adjacent_tens_third_neighbor c hH hAlpha hSpokes hA10 hpH hp10 hrH hr10 hpr hvH hv9 hv7
  . exact rank_twelve_no_eight_ten_a_adjacent_tens_impossible_oriented c hH hAlpha hSpokes
      hA10 hpH hp10 hrH hr10 hpr hqOut hqp hqr hpq hvH hv9 hv7
  . have hrp : Bare G r p := ⟨hpr.1.symm, fun ⟨z, hrz, hpz⟩ => hpr.2 ⟨z, hpz, hrz⟩⟩
    exact rank_twelve_no_eight_ten_a_adjacent_tens_impossible_oriented c hH hAlpha hSpokes
      hA10 hrH hr10 hpH hp10 hrp hqOut hqr hqp hrq hvH hv9 hv7

#print axioms rank_twelve_no_eight_ten_a_adjacent_tens_impossible_oriented
#print axioms rank_twelve_no_eight_ten_a_adjacent_tens_impossible
end Erdos151.Order67
