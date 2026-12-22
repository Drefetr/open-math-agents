import Order67ThirteenHighTwelveElevenFourUniqueTripleUnique

/-! The unique old grade-ten high is bare to exactly the four non-q externals. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_old_ten_geometry
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) :
    ∃ s ∈ bareRow G u ∩ H, bareDegree G s = 10 ∧ spokes G H s = 5 ∧
      ¬ Bare G s q ∧ ((H \ bareRow G u).erase u).erase q ⊆ bareRow G s := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hqW := hSub hqT
  have hp := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hSat := rank_twelve_eleven_four_unique_hub_three_old_saturates_row c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hqW hp.1
  change (∑ x ∈ S, bareDegree G x) = 64 ∧
    (S.filter (fun x => bareDegree G x = 10)).card = 1 ∧ _ at hSat
  obtain ⟨ s, hsF ⟩ := card_pos.mp (by omega : 0 < (S.filter (fun x => bareDegree G x = 10)).card)
  have hsS := (mem_filter.mp hsF).1
  have hs10 := (mem_filter.mp hsF).2
  have hsB := (mem_inter.mp hsS).1
  have hsH := (mem_inter.mp hsS).2
  have hus := (mem_filter.mp hsB).2
  have hsu : Bare G s u := ⟨ hus.1.symm, fun ⟨ z, hsz, huz ⟩ => hus.2 ⟨ z, huz, hsz ⟩ ⟩
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hsH hs10
  have hn6 : spokes G H s ≠ 6 := fun he =>
    rank_twelve_eleven_four_unique_hub_no_old_ten_six c hH hAlpha hSpokes huH hu11 hu4 hUnique hsH hus hs10 he
  have huW : u ∉ W := fun h => (ne_of_mem_erase h) rfl
  have hBInd : G.IsIndepSet B := bare_row_independent u
  have he : H.filter (Bare G s) = insert u (W.filter (Bare G s)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨ hxH, hsx ⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hxB : x ∉ B := fun hxB => hBInd hsB hxB hsx.1.ne hsx.1
        exact ⟨ mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩, hsx ⟩
    · rintro (rfl | ⟨ hxW, hsx ⟩)
      · exact ⟨ huH, hsu ⟩
      · exact ⟨ (mem_sdiff.mp (mem_of_mem_erase hxW)).1, hsx ⟩
  have hContact : bareContacts G H s = bareContacts G W s + 1 := by
    change (H.filter (Bare G s)).card = (W.filter (Bare G s)).card + 1
    rw [he, card_insert_of_notMem (fun h => huW (mem_filter.mp h).1)]
  have hCut := (bare_row_cut (G := G) (H := H) s).1
  have hCut2 := (bare_row_cut (G := G) (H := H) s).2
  have hWlow : 4 ≤ bareContacts G W s := by omega
  have hGeo := rank_twelve_eleven_four_unique_hub_external_triple_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  change W.filter (Bare G q) = W \ T at hGeo
  have hsNotQ : ¬ Bare G s q := by
    intro hsq
    have hqRow : q ∈ bareRow G s := mem_filter.mpr ⟨ mem_univ _, hsq ⟩
    have hRowInd : G.IsIndepSet (bareRow G s) := bare_row_independent s
    have hSmall : W.filter (Bare G s) ⊆ T := by
      intro x hx
      have hxW := (mem_filter.mp hx).1
      have hsx := (mem_filter.mp hx).2
      by_contra hxT
      have hxQ : x ∈ W.filter (Bare G q) := hGeo.symm ▸ mem_sdiff.mpr ⟨ hxW, hxT ⟩
      have hqx := (mem_filter.mp hxQ).2.1
      have hxRow : x ∈ bareRow G s := mem_filter.mpr ⟨ mem_univ _, hsx ⟩
      exact hRowInd hqRow hxRow hqx.ne hqx
    have hh := card_le_card hSmall
    change bareContacts G W s ≤ T.card at hh
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    have hS7 : S.card = 7 := by
      have hh := (bare_row_cut (G := G) (H := H) u).1
      change S.card + spokes G H u = bareDegree G u at hh
      omega
    rw [inter_comm H B, hS7, hH] at hc
    omega
  have hW5 : W.card = 5 := by
    change ((H \ B).erase u).card = 5
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hW4 : (W.erase q).card = 4 := by rw [card_erase_of_mem hqW, hW5]
  have hWsub : W.filter (Bare G s) ⊆ W.erase q := by
    intro x hx
    have hxW := (mem_filter.mp hx).1
    have hsx := (mem_filter.mp hx).2
    have hxq : x ≠ q := fun he => hsNotQ (he ▸ hsx)
    exact mem_erase.mpr ⟨ hxq, hxW ⟩
  have hEq : W.filter (Bare G s) = W.erase q := eq_of_subset_of_card_le hWsub (by
    change (W.erase q).card ≤ bareContacts G W s
    omega)
  have hAll : W.erase q ⊆ bareRow G s := by
    intro x hx
    have hh := (mem_filter.mp (hEq.symm ▸ hx)).2
    exact mem_filter.mpr ⟨ mem_univ _, hh ⟩
  have hs5 : spokes G H s = 5 := by
    have hh := card_le_card hWsub
    change bareContacts G W s ≤ (W.erase q).card at hh
    omega
  exact ⟨ s, hsS, hs10, hs5, hsNotQ, hAll ⟩

#print axioms rank_twelve_eleven_four_unique_hub_old_ten_geometry
end Erdos151.Order67
