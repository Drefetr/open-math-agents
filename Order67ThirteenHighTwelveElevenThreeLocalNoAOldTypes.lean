import Order67ThirteenHighTwelveElevenThreeLocalNoATenSpoke

/-! Exact no-(9,7), no-grade-ten old-high classification. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hNoTen : ∀ x ∈ bareRow G u ∩ H, bareDegree G x ≠ 10) :
    let S := bareRow G u ∩ H
    (∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 9 ∧ spokes G H x = 6)) ∧
    (S.filter (fun x => spokes G H x = 6)).card = 4 ∧
    (S.filter (fun x => spokes G H x = 7)).card = 4 := by
  let S := bareRow G u ∩ H
  have hSat := rank_twelve_eleven_three_local_row_without_nine_seven_saturates c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  change (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧
    (∀ x ∈ S, bareDegree G x = 8 + (7 - spokes G H x)) ∧ _ at hSat
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hType : ∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 9 ∧ spokes G H x = 6) := by
    intro x hx
    have hEq := hSat.2.1 x hx
    have hCap := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2
    have hnt := hNoTen x hx
    have hs := hSpokes x (mem_inter.mp hx).2
    omega
  have hIndicators : (∑ x ∈ S, (7 - spokes G H x)) =
      (S.filter (fun x => spokes G H x = 6)).card := by
    calc
      _ = ∑ x ∈ S, (if spokes G H x = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hType x hx with h | h <;> simp [h.2]
      _ = _ := by rw [← sum_filter]; simp
  have hT4 : (S.filter (fun x => spokes G H x = 6)).card = 4 := by omega
  have hSplit := card_filter_add_card_filter_not (s := S) (fun x => spokes G H x = 6)
  have he : S.filter (fun x => ¬ spokes G H x = 6) = S.filter (fun x => spokes G H x = 7) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hn⟩
      rcases hType x hx with h | h
      · exact ⟨hx, h.2⟩
      · exact False.elim (hn h.2)
    · rintro ⟨hx, hs⟩
      exact ⟨hx, by omega⟩
  rw [he] at hSplit
  have hLeaf4 : (S.filter (fun x => spokes G H x = 7)).card = 4 := by omega
  exact ⟨hType, hT4, hLeaf4⟩

#print axioms rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types
end Erdos151.Order67
