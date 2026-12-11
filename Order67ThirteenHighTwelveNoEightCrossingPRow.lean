import Order67ThirteenHighTwelveNoEightPAEdgeBipartition
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourAProfile
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! Extract the high support of an actual P–A terminal in the ambient graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing

theorem rank_twelve_high_contacts_add_spokes
    (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :
    bareContacts G H v + spokes G H v = bareDegree G v := by
  obtain ⟨h, hEq⟩ := bare_row_cut (G := G) (H := H) v
  simpa only [hEq] using h

open Classical in
theorem rank_twelve_no_eight_p_a_crossing_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hap : Bare G a p) :
    ∃ X S : Finset (Fin 67), X ⊆ H ∧ X.card = 6 ∧ G.IsIndepSet X ∧
      (∀ v ∈ H \ X, 2 ≤ bareContacts G X v) ∧
      S ⊆ H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7) ∧
      ((S.card = 5 ∧ X = insert p S) ∨
        (S.card = 4 ∧ ∃ x ∈ H, p ≠ x ∧ bareDegree G x = 8 ∧
          spokes G H x = 7 ∧ X = insert p (insert x S))) := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH ha9 ha7
  let X := J ∩ H
  let S := X.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap⟩, hpH⟩)
  have hpX : p ∈ X := mem_inter.mpr ⟨hpJ, hpH⟩
  have hpS : p ∉ S := fun h => by have := (mem_filter.mp h).2.1; omega
  have hSat := (rank_twelve_no_eight_p_a_terminal_zero_shortage ctx hH hAlpha hSp
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet).2
  have hLower (v : Fin 67) (hv : v ∈ H \ X) : 2 ≤ bareContacts G X v := by
    by_cases hva : v = a
    · subst v
      have he : X.filter (Bare G a) = bareRow G a ∩ H := by
        ext y
        simp only [X, bareRow, mem_filter, mem_inter, mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hyH⟩, hay⟩ => ⟨hay, hyH⟩,
          fun ⟨hay, hyH⟩ => ⟨⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hay⟩, hyH⟩),
            hyH⟩, hay⟩⟩
      change 2 ≤ (X.filter (Bare G a)).card
      rw [he]
      have hc := (bare_row_cut (G := G) (H := H) a).1
      omega
    · obtain ⟨hvH, hvX⟩ := mem_sdiff.mp hv
      exact hSat v (mem_sdiff.mpr ⟨hvH, fun hvJ => hvX (mem_inter.mpr ⟨hvJ, hvH⟩)⟩) hva
  refine ⟨X, S, inter_subset_right, hWidth, hJ.mono (coe_subset.mpr inter_subset_left),
    hLower, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvX, hType⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp hvX).2, hType⟩
  have hS4 : 4 ≤ S.card := (rank_twelve_no_eight_nine_seven_terminal_ten_profile ctx hH hAlpha
    hSp haH hJ hLocal hJ11 hWidth hRet hTotal hpH hpJ hp10).2.2
  have hX6 : X.card = 6 := hWidth
  have hOutside := card_sdiff_add_card_eq_card (filter_subset _ X : S ⊆ X)
  change (X \ S).card + S.card = X.card at hOutside
  have hpOutside : p ∈ X \ S := mem_sdiff.mpr ⟨hpX, hpS⟩
  have hOutsidePos := card_pos.mpr ⟨p, hpOutside⟩
  have hS5 : S.card ≤ 5 := by omega
  by_cases hf : S.card = 5
  · left
    refine ⟨hf, (eq_of_subset_of_card_le (insert_subset hpX (filter_subset _ _)) ?_).symm⟩
    rw [card_insert_of_notMem hpS, hf, hX6]
  have hf4 : S.card = 4 := by omega
  right
  refine ⟨hf4, ?_⟩
  obtain ⟨u, w, huw, hPair, hTypes⟩ := rank_twelve_no_eight_nine_seven_terminal_four_a_profile
    ctx hH hAlpha hSp haH hJ hLocal hJ11 hWidth hRet hTotal hf4
  change X \ S = {u, w} at hPair
  have hpPair : p = u ∨ p = w := by
    rw [hPair] at hpOutside
    simpa only [mem_insert, mem_singleton] using hpOutside
  have huX : u ∈ X := (mem_sdiff.mp (hPair.symm ▸ mem_insert_self u {w})).1
  have hwX : w ∈ X := (mem_sdiff.mp (hPair.symm ▸ mem_insert_of_mem (mem_singleton_self w))).1
  have hShape : X = insert u (insert w S) := by
    ext v
    constructor
    · intro hvX
      by_cases hvS : v ∈ S
      · exact mem_insert_of_mem (mem_insert_of_mem hvS)
      · have hvPair : v ∈ ({u, w} : Finset _) := hPair ▸ mem_sdiff.mpr ⟨hvX, hvS⟩
        simp only [mem_insert, mem_singleton] at hvPair
        simp only [mem_insert]
        tauto
    · intro hv
      rcases mem_insert.mp hv with rfl | hv
      · exact huX
      rcases mem_insert.mp hv with rfl | hv
      · exact hwX
      · exact (mem_filter.mp hv).1
  rcases hTypes with ⟨hu10, _, hw8, hw7⟩ | ⟨hw10, _, hu8, hu7⟩ | ⟨hu9, _, hw9, _⟩
  · have he : p = u := hpPair.resolve_right (fun h => by rw [h] at hp10; omega)
    subst p
    exact ⟨w, (mem_inter.mp hwX).2, huw, hw8, hw7, hShape⟩
  · have he : p = w := hpPair.resolve_left (fun h => by rw [h] at hp10; omega)
    subst p
    exact ⟨u, (mem_inter.mp huX).2, huw.symm, hu8, hu7, hShape.trans (insert_comm _ _ _)⟩
  · rcases hpPair with rfl | rfl <;> omega

#print axioms rank_twelve_no_eight_p_a_crossing_support
end Erdos151.Order67
