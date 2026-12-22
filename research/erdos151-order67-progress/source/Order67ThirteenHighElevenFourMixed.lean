import Order67ThirteenHighElevenFourNonbare

/-! Four eight-spoke highs have no ordinary high edge to a nonhub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_four_eights_no_mixed_ordinary
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 4)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (haH : a ∈ H) (ha8 : spokes G H a ≠ 8) : ¬ G.Adj u a := by
  intro hua
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have haX : a ∈ X := mem_sdiff.mpr ⟨haH,fun h => ha8 (mem_filter.mp h).2⟩
  have hBare := rank_eleven_four_eights_no_nonbare_mixed c hH hAlpha hMany huH hu8 haH ha8 hua
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj a x :=
    fun h => (mem_filter.mp hx).2.2 ⟨a,hua.symm,h⟩
  obtain ⟨J,hJ,hn,haJ,hWidth,hRet⟩ :=
    rank_eleven_four_eights_missed_high_terminal c hH hAlpha hMany.ge huH hu8 haH hua.ne.symm hMiss
  have haJX : a ∈ J ∩ X := mem_inter.mpr ⟨haJ,haX⟩
  obtain ⟨b,hbJX,hba,_,_,hUCap,hGrades⟩ :=
    rank_eleven_four_eights_terminal_nonhub_types c hH hAlpha hMany huH hu8 hJ hn hWidth hRet a haJX
  obtain ⟨hbJ,hbX⟩ := mem_inter.mp hbJX
  obtain ⟨hbH,hbU⟩ := mem_sdiff.mp hbX
  let N := J.filter (Bare G u)
  have hNParts : bareContacts G (J \ H) u + (N ∩ H).card = bareContacts G J u := by
    have h := card_sdiff_add_card_inter N H
    have he : N \ H = (J \ H).filter (Bare G u) := by ext x; simp [N]; tauto
    rw [he] at h
    exact h
  have haN : a ∈ N ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨haJ,hBare⟩,haH⟩
  have h7 : 7 ≤ bareContacts G J u := by
    have h := card_pos.mpr ⟨a,haN⟩
    omega
  obtain ⟨ha11,hb11⟩ := hGrades h7
  have hbu : ¬ G.Adj b u := by
    intro h
    have hbuB := rank_eleven_grade_eleven_pure hAlpha hb11 u h
    have hubB : Bare G u b := ⟨hbuB.1.symm,fun ⟨z,hz₁,hz₂⟩ => hbuB.2 ⟨z,hz₂,hz₁⟩⟩
    have hSub : ({a,b} : Finset (Fin 67)) ⊆ N ∩ H :=
      insert_subset haN (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_filter.mpr ⟨hbJ,hubB⟩,hbH⟩))
    have hh := card_le_card hSub
    rw [card_pair hba.symm] at hh
    omega
  have hbMiss (x : Fin 67) (hx : x ∈ U) : ¬ G.Adj b x := by
    by_cases hxu : x = u
    · exact hxu.symm ▸ hbu
    · have hJU := (rank_eleven_four_eights_terminal_profile c hH hAlpha hMany huH hu8 hJ hn hWidth hRet).1
      change J ∩ U = U.erase u at hJU
      have hxJ := (mem_inter.mp (show x ∈ J ∩ U from hJU.symm ▸ mem_erase.mpr ⟨hxu,hx⟩)).1
      exact fun h => hJ hbJ hxJ h.ne h
  have hδ := (rank_eleven_four_eights_terminal_profile c hH hAlpha hMany huH hu8 hJ hn hWidth hRet).2.2.2.1
  have haC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha haH ha11
  have hbC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hbH hb11
  have hPair : ({a,b} : Finset (Fin 67)) ⊆ J ∩ H :=
    insert_subset (mem_inter.mpr ⟨haJ,haH⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbJ,hbH⟩))
  have hPairD := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hba.symm] at hPairD
  have hb5 : spokes G H b = 5 := by omega
  let R := ManyHigh.bareRow G b
  have hR := TwelveHighUpper.bare_row_independent (G := G) b
  have hR11 : R.card = 11 := (TwelveHighUpper.bare_row_card b).trans hb11
  have hbR : b ∉ R := fun h => (mem_filter.mp h).2.1.ne rfl
  have hRU : R ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hbMiss x (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2.1
  have hRlow : bareContacts G (R \ H) b = 5 := by
    have he : (R \ H).filter (Bare G b) = (lows H).filter (Bare G b) := by
      ext x
      simp [R,ManyHigh.bareRow,lows]
      tauto
    change ((R \ H).filter (Bare G b)).card = 5
    rw [he]
    exact hb5
  have hEff : 74 ≤ effective G R := effective_floor_at_local_eleven c.fourFree c.no14 hR
    (ordinary_local_of_maximum_independent hR (hR11.trans hAlpha.symm)) hR11
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hR hbH hbR hEff
  have hb8 : spokes G H b ≠ 8 := fun h => hbU (mem_filter.mpr ⟨hbH,h⟩)
  simp only [hb8,if_false] at hBudget
  change 74 + U.card + bareContacts G (R \ H) b + _ + _ + _ ≤ 5 * R.card + 26 + 0 +
    2 * (R ∩ U).card at hBudget
  rw [hR11,hRlow,hRU,card_empty,show U.card = 4 from hMany] at hBudget
  omega

#print axioms rank_eleven_four_eights_no_mixed_ordinary
end Erdos151.Order67
