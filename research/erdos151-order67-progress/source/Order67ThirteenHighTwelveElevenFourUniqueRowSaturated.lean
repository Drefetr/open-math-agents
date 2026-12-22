import Order67ThirteenHighTwelveElevenFourUniqueTripleProfile

/-! External crossing excess above two has total at most one. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_three_old_saturates_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hq : q ∈ (H \ bareRow G u).erase u)
    (hq3 : 3 ≤ bareContacts G (bareRow G u ∩ H) q) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    (∑ x ∈ S, bareDegree G x) = 64 ∧
      (S.filter (fun x => bareDegree G x = 10)).card = 1 ∧
      ∀ x ∈ S, 9 ≤ bareDegree G x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let P := S.filter (fun x => bareDegree G x = 10)
  have hB : G.IsIndepSet B := bare_row_independent u
  have hS7 : S.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hP1 : P.card ≤ 1 := rank_twelve_eleven_four_unique_hub_at_most_one_old_ten
    c hH hAlpha hSpokes huH hu11 hu4 hUnique
  have hGradeEach : ∀ x ∈ S, bareDegree G x ≤ 9 + (if x ∈ P then 1 else 0) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hc := rank_twelve_eleven_four_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu4 hxH hux
    by_cases he : bareDegree G x = 10
    · have hxP : x ∈ P := mem_filter.mpr ⟨ hx, he ⟩
      simp [hxP, he]
    · by_cases hxP : x ∈ P <;> simp [hxP] <;> omega
  have hGrade := sum_le_sum hGradeEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS7] at hGrade
  have hInd : (∑ x ∈ S, if x ∈ P then 1 else 0) = P.card := by
    have he : S.filter (fun x => x ∈ P) = P := by ext x; simp [P, and_assoc]
    rw [← sum_filter, he]
    simp
  rw [hInd] at hGrade
  have hEach : ∀ s ∈ S, bareContacts G W s + 8 = bareDegree G s + (7 - spokes G H s) := by
    intro s hs
    have hsB := (mem_inter.mp hs).1
    have hsH := (mem_inter.mp hs).2
    have hus := (mem_filter.mp hsB).2
    have hsu : Bare G s u := ⟨ hus.1.symm, fun ⟨ a, hsa, hua ⟩ => hus.2 ⟨ a, hua, hsa ⟩ ⟩
    have huW : u ∉ W := fun h => (ne_of_mem_erase h) rfl
    have he : H.filter (Bare G s) = insert u (W.filter (Bare G s)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨ hxH, hsx ⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have hxB : x ∉ B := fun hxB => hB hsB hxB hsx.1.ne hsx.1
          exact ⟨ mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩, hsx ⟩
      · rintro (rfl | ⟨ hxW, hsx ⟩)
        · exact ⟨ huH, hsu ⟩
        · exact ⟨ (mem_sdiff.mp (mem_of_mem_erase hxW)).1, hsx ⟩
    have hContact : bareContacts G H s = bareContacts G W s + 1 := by
      change (H.filter (Bare G s)).card = (W.filter (Bare G s)).card + 1
      rw [he, card_insert_of_notMem (fun h => huW (mem_filter.mp h).1)]
    have hc := (bare_row_cut (G := G) (H := H) s).1
    have he2 := (bare_row_cut (G := G) (H := H) s).2
    have hs := hSpokes s hsH
    omega
  have hSumEq := sum_congr rfl hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS7, sum_add_distrib] at hSumEq
  have hSwap := sum_bareContacts_comm (G := G) S W
  have hBudget := rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 ∧ 63 ≤ (∑ x ∈ S, bareDegree G x) ∧
    7 + (∑ x ∈ S, (7 - spokes G H x)) ≤ ∑ x ∈ W, min (bareContacts G S x) 2 at hBudget
  have hMin : (∑ x ∈ W, min (bareContacts G S x) 2) +
      (∑ x ∈ W, (bareContacts G S x - 2)) = ∑ x ∈ W, bareContacts G S x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    omega
  have hqEx := single_le_sum (s := W) (f := fun x => bareContacts G S x - 2)
    (fun _ _ => Nat.zero_le _) hq
  change 3 ≤ bareContacts G S q at hq3
  have hGradeEq : (∑ x ∈ S, bareDegree G x) = 64 := by omega
  have hPone : P.card = 1 := by omega
  have hEq : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (9 + (if x ∈ P then 1 else 0)) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hS7, hInd, hPone]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hGradeEach).mp hEq
  change (∑ x ∈ S, bareDegree G x) = 64 ∧ P.card = 1 ∧
    ∀ x ∈ S, 9 ≤ bareDegree G x
  exact ⟨hGradeEq, hPone, fun x hx => by have hh := hPoint x hx; omega⟩

#print axioms rank_twelve_eleven_four_unique_hub_three_old_saturates_row
end Erdos151.Order67
