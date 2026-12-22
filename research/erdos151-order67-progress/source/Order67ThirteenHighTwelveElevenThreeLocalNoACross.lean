import Order67ThirteenHighTwelveElevenThreeLocalNoA

/-! The no-(9,7) local row has exact two-contact external vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    (∀ s ∈ S, bareContacts G W s = 2 * (7 - spokes G H s)) ∧
      ∀ x ∈ W, bareContacts G S x = 2 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hSat := rank_twelve_eleven_three_local_row_without_nine_seven_saturates c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  change (∑ s ∈ S, (7 - spokes G H s)) = 4 ∧
    (∀ s ∈ S, bareDegree G s = 8 + (7 - spokes G H s)) ∧
    ∀ x ∈ W, 2 ≤ bareContacts G S x at hSat
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hEach : ∀ s ∈ S, bareContacts G W s = 2 * (7 - spokes G H s) := by
    intro s hs
    have hsB := (mem_inter.mp hs).1
    have hsH := (mem_inter.mp hs).2
    have hus := (mem_filter.mp hsB).2
    have hsu : Bare G s u := ⟨hus.1.symm, fun ⟨a, hsa, hua⟩ => hus.2 ⟨a, hua, hsa⟩⟩
    have huW : u ∉ W := fun h => (ne_of_mem_erase h) rfl
    have he : H.filter (Bare G s) = insert u (W.filter (Bare G s)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hxH, hsx⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have hxB : x ∉ B := by
            intro hxB
            exact hB hsB hxB hsx.1.ne hsx.1
          exact ⟨mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩, hsx⟩
      · rintro (rfl | ⟨hxW, hsx⟩)
        · exact ⟨huH, hsu⟩
        · exact ⟨(mem_sdiff.mp (mem_of_mem_erase hxW)).1, hsx⟩
    have hContact : bareContacts G H s = bareContacts G W s + 1 := by
      change (H.filter (Bare G s)).card = (W.filter (Bare G s)).card + 1
      rw [he, card_insert_of_notMem (fun h => huW (mem_filter.mp h).1)]
    have hCut := (bare_row_cut (G := G) (H := H) s).1
    have hCut2 := (bare_row_cut (G := G) (H := H) s).2
    change (bareRow G s ∩ H).card + spokes G H s = bareDegree G s at hCut
    change (bareRow G s ∩ H).card = bareContacts G H s at hCut2
    have hsEq := hSat.2.1 s hs
    have hsCap := hSpokes s hsH
    omega
  have hSum : (∑ s ∈ S, bareContacts G W s) = 8 := by
    calc
      _ = ∑ s ∈ S, 2 * (7 - spokes G H s) := sum_congr rfl hEach
      _ = 8 := by rw [← mul_sum, hSat.1]; norm_num
  have hSwap := sum_bareContacts_comm (G := G) S W
  have hLower := sum_le_sum hSat.2.2
  rw [sum_const, smul_eq_mul, hW4] at hLower
  have hEq : (∑ x ∈ W, (2 : ℕ)) = ∑ x ∈ W, bareContacts G S x := by
    simp only [sum_const, smul_eq_mul, hW4]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hSat.2.2).mp hEq
  exact ⟨hEach, fun x hx => (hPoint x hx).symm⟩

#print axioms rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings
end Erdos151.Order67
