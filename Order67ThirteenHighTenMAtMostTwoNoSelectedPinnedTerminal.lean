import Order67ThirteenHighTenMAtMostTwoNoSelectedMatePin
import Order67ThirteenHighTenMAtMostTwoNoSelectedSecondTerminal

/-! The grade-eight mark's second terminal is rooted at the selected grade-eight
high; dropping that shared anchor saves one unit in the terminal width bound. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bareContacts_low_high_split (I : Finset (Fin 67)) (z : Fin 67) :
    bareContacts G I z = bareContacts G (I \ H) z + bareContacts G (I ∩ H) z := by
  classical
  let L := (I \ H).filter (Bare G z)
  let U := (I ∩ H).filter (Bare G z)
  have hUnion : L ∪ U = I.filter (Bare G z) := by
    ext x
    simp only [Finset.mem_union, L, U, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨⟨hxI, _⟩, hBare⟩ | ⟨⟨hxI, _⟩, hBare⟩) <;> exact ⟨hxI, hBare⟩
    · rintro ⟨hxI, hBare⟩
      by_cases hxH : x ∈ H
      · exact Or.inr ⟨⟨hxI, hxH⟩, hBare⟩
      · exact Or.inl ⟨⟨hxI, hxH⟩, hBare⟩
  have hDisjoint : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_inter.mp (mem_filter.mp hy).1).2
  unfold bareContacts
  rw [← hUnion, card_union_of_disjoint hDisjoint]

open Classical in
theorem thirteen_ten_mle2_no_selected_pinned_second_terminal
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ w ∈ K ∩ H, ∃ J : Finset (Fin 67), ∃ m : ℕ,
        bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J m ∧
        ((m = 1 ∨ m = 2) ∧ 8 - m ≤ bareContacts G J z ∧
          7 - m ≤ bareContacts G (J \ H) z ∧
          (w ∈ J ∨ (J ∩ H).card ≤ 2 * m) ∧
          (spokes G H w = 5 ∨ spokes G H w = 6) ∧
          (w ∈ J → 7 - m ≤ bareContacts G (J \ H) z) ∧
          (w ∉ J → 8 - m ≤ bareContacts G (J \ H) z)) := by
  obtain ⟨z, hzM, w, hwT, hz8, hzw, hw8⟩ :=
    thirteen_ten_mle2_no_selected_mark_mate_pinned
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  have hzH := (mem_filter.mp hzM).1
  have hz7 := (mem_filter.mp hzM).2
  have hwSpoke : spokes G H w = 5 ∨ spokes G H w = 6 := by
    obtain ⟨_, _, _, _, hFiveSix, _, _, _, _, _, _⟩ :=
      thirteen_ten_mle2_no_selected_two_mark_row_totals
        hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
    exact hFiveSix w hwT
  obtain ⟨J, m, hJ, hLocal, hChain, hmCase, hARetain, hCRetain, hWidthJ⟩ :=
    thirteen_ten_seven_spoke_grade_eight_second_terminal
      hG hNo14 hAlpha hLow hzH hz7 hz8
  by_cases hwJ : w ∈ J
  · exact ⟨z, hzM, w, hwT, J, m, hz8, hzw, hw8, hJ, hLocal, hChain,
      hmCase, hARetain, hCRetain, Or.inl hwJ, hwSpoke,
      (fun _ => hCRetain), (fun h => (h.elim hwJ))⟩
  · let A := bareRow G z
    have hAHigh : (A ∩ H).card = 1 := by
      have hCut := bare_grade_spoke_split (G := G) (H := H) z
      have hSet : A ∩ H = H.filter (Bare G z) := by
        ext x
        simp [A, bareRow, and_comm]
      rw [hz8, hz7] at hCut
      have hCard : (H.filter (Bare G z)).card = 1 := by
        have hContact : bareContacts G H z = 1 := by omega
        simpa [bareContacts] using hContact
      simpa [hSet] using hCard
    have hwA : w ∈ A ∩ H := by
      have hwBare : w ∈ A := by
        exact mem_filter.mpr ⟨mem_univ _, hzw⟩
      exact mem_inter.mpr ⟨hwBare, (mem_inter.mp hwT).2⟩
    obtain ⟨a, hAeq⟩ := card_eq_one.mp hAHigh
    have hwa : w = a := by simpa [hAeq] using hwA
    have hAdded : (J \ A).card ≤ 2 * m :=
      (enlargement_chain_bounds hChain).2.2
    have hSub : J ∩ H ⊆ J \ A := by
      intro x hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hxA : x ∉ A := by
        intro hxA
        have hxIn := mem_inter.mpr ⟨hxA, hxH⟩
        have hxa : x = a := by simpa [hAeq] using hxIn
        have : w ∈ J := by simpa [hxa, hwa] using hxJ
        exact hwJ this
      exact mem_sdiff.mpr ⟨hxJ, hxA⟩
    have hWidthDrop : (J ∩ H).card ≤ 2 * m :=
      (card_le_card hSub).trans hAdded
    have hNoHighContact : bareContacts G (J ∩ H) z = 0 := by
      have hEmpty : (J ∩ H).filter (Bare G z) = ∅ := by
        ext x
        constructor
        · intro hx
          have hxJ := (mem_inter.mp (mem_filter.mp hx).1).1
          have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
          have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
          have hxPair : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
          have hxa : x = a := by simpa [hAeq] using hxPair
          have hwIn : w ∈ J := by simpa [hxa, hwa] using hxJ
          exact (hwJ hwIn).elim
        · intro hx
          exact False.elim (by simpa using hx)
      simpa [bareContacts] using hEmpty
    have hLowStrong : 8 - m ≤ bareContacts G (J \ H) z := by
      have hSplit := bareContacts_low_high_split (G := G) (H := H) J z
      rw [hNoHighContact, add_zero] at hSplit
      omega
    exact ⟨z, hzM, w, hwT, J, m, hz8, hzw, hw8, hJ, hLocal, hChain,
      hmCase, hARetain, hCRetain, Or.inr hWidthDrop, hwSpoke,
      (fun h => hCRetain), (fun _ => hLowStrong)⟩

#print axioms thirteen_ten_mle2_no_selected_pinned_second_terminal

end

end Erdos151.Order67.ElevenHighThirteen
