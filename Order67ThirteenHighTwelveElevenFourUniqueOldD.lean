import Order67ThirteenHighTwelveElevenFourNineSevenRetained

/-! A (10,6) old spoke of a unique (11,4) hub forces two external D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_ten_six_has_two_ten_six_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) :
    let T := (bareRow G q ∩ H).erase u
    T.card = 3 ∧ (∀ x ∈ T, bareDegree G x = 10) ∧
      2 ≤ (T.filter (fun x => spokes G H x = 6)).card := by
  let B := bareRow G q
  let S := B ∩ H
  let T := S.erase u
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqu : Bare G q u := ⟨ huq.1.symm, fun ⟨ z, hqz, huz ⟩ => huq.2 ⟨ z, huz, hqz ⟩ ⟩
  have huB : u ∈ B := mem_filter.mpr ⟨ mem_univ _, hqu ⟩
  have huS : u ∈ S := mem_inter.mpr ⟨ huB, huH ⟩
  have hS4 : S.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hT3 : T.card = 3 := by change (S.erase u).card = 3; rw [card_erase_of_mem huS, hS4]
  have hRet : bareContacts G (B \ H) q = 6 := by
    have he : bareContacts G (B \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B q = 10 := by
    change (B.filter (Bare G q)).card = 10
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  have hLocal := rank_twelve_eleven_ten_six_neighbor_bare_row_local c hH hAlpha hSpokes
    huH hu11 (by omega) hqH huq hq10 hq6
  have hCap : ∀ x ∈ T, bareDegree G x ≤ 10 := by
    intro x hx
    exact hUnique x (mem_inter.mp (mem_of_mem_erase hx)).2 (ne_of_mem_erase hx)
  have hGrades := rank_twelve_local_ten_six_unique_eleven_other_highs_ten c hqH hq10 hq6
    huH hqu hu11 hLocal hCap
  change ∀ x ∈ T, bareDegree G x = 10 at hGrades
  have hBudget := rank_twelve_eleven_four_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu4 hqH hB hLocal hB10 hS4 huB (by omega) (by omega)
  have hDelta := hBudget.2
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 4 at hDelta
  have hEach : ∀ x ∈ T, 2 ≤ (7 - spokes G H x) + (if spokes G H x = 6 then 1 else 0) := by
    intro x hx
    have hxH := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hx10 := hGrades x hx
    have hc := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
    by_cases he : spokes G H x = 6 <;> simp [he] <;> omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hT3, sum_add_distrib] at hSum
  have hCount : (∑ x ∈ T, if spokes G H x = 6 then 1 else 0) =
      (T.filter (fun x => spokes G H x = 6)).card := by
    rw [← sum_filter]
    simp
  rw [hCount] at hSum
  change T.card = 3 ∧ (∀ x ∈ T, bareDegree G x = 10) ∧
    2 ≤ (T.filter (fun x => spokes G H x = 6)).card
  exact ⟨hT3, hGrades, by omega⟩

#print axioms rank_twelve_eleven_four_unique_hub_ten_six_has_two_ten_six_spokes
end Erdos151.Order67
