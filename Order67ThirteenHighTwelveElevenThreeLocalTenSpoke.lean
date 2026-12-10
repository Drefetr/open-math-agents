import Order67ThirteenHighTwelveElevenThreeLocalUniqueHasA

/-! Any grade-ten old high forces the external quartet independent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_ten_old_high_forces_external_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10) :
    spokes G H s = 5 ∧ G.IsIndepSet (↑(((H \ bareRow G u).erase u) : Finset (Fin 67)) : Set (Fin 67)) ∧
      ∀ x ∈ (H \ bareRow G u).erase u, Bare G s x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hsB := (mem_inter.mp hs).1
  have hsH := (mem_inter.mp hs).2
  have hus := (mem_filter.mp hsB).2
  have hsu : Bare G s u := ⟨hus.1.symm, fun ⟨a, hsa, hua⟩ => hus.2 ⟨a, hua, hsa⟩⟩
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have huW : u ∉ W := fun h => (ne_of_mem_erase h) rfl
  have he : H.filter (Bare G s) = insert u (W.filter (Bare G s)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hxH, hsx⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hxB : x ∉ B := fun hxB => hB hsB hxB hsx.1.ne hsx.1
        exact ⟨mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩, hsx⟩
    · rintro (rfl | ⟨hxW, hsx⟩)
      · exact ⟨huH, hsu⟩
      · exact ⟨(mem_sdiff.mp (mem_of_mem_erase hxW)).1, hsx⟩
  have hContact : bareContacts G H s = bareContacts G W s + 1 := by
    change (H.filter (Bare G s)).card = (W.filter (Bare G s)).card + 1
    rw [he, card_insert_of_notMem (fun h => huW (mem_filter.mp h).1)]
  have hWCap : bareContacts G W s ≤ 4 := by
    have hh := card_le_card (filter_subset (Bare G s) W)
    change bareContacts G W s ≤ W.card at hh
    omega
  have hCut := (bare_row_cut (G := G) (H := H) s).1
  have hCut2 := (bare_row_cut (G := G) (H := H) s).2
  change (bareRow G s ∩ H).card + spokes G H s = bareDegree G s at hCut
  change (bareRow G s ∩ H).card = bareContacts G H s at hCut2
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hsH hs10
  have hn6 : spokes G H s ≠ 6 := fun hs6 =>
    rank_twelve_eleven_three_no_ten_six_neighbor c hH hAlpha hSpokes huH hu11 hu3 hsH hus hs10 hs6
  have hs5 : spokes G H s = 5 := by omega
  have hs4 : bareContacts G W s = 4 := by omega
  have heW : W.filter (Bare G s) = W := by
    apply eq_of_subset_of_card_le (filter_subset _ W)
    change W.card ≤ bareContacts G W s
    omega
  have hAll : ∀ x ∈ W, Bare G s x := by
    intro x hx
    exact (mem_filter.mp (heW.symm ▸ hx)).2
  have hInd : G.IsIndepSet W := by
    intro x hx y hy hxy hxyAdj
    have hsx := hAll x hx
    have hsy := hAll y hy
    exact hsx.2 ⟨y, hsy.1.symm, hxyAdj.symm⟩
  exact ⟨hs5, hInd, hAll⟩

#print axioms rank_twelve_eleven_three_ten_old_high_forces_external_independent
end Erdos151.Order67
