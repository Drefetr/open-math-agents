import Order67CompulsoryLowBudget

/-! The zero-excess receiver separates two chosen entrants across the discard pairs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem cycle_full_bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, h1, h2⟩ => h.2 ⟨z, h2, h1⟩⟩

/-- If both distinguished entrants are in the zero-excess receiver with
the center, one must be in each discard pair. A discarded low bare to a
common neighbor of the two distinguished entrants is then impossible. -/
theorem saturated_two_swap_no_discard_at_common_neighbor
    {I K H R : Finset (Fin n)} {x p q u l : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ a ∈ I, Bare G x a) (hxR : x ∈ R ∩ H) (hxNew : x ∉ K \ I)
    (hpNew : p ∈ K \ I) (hqNew : q ∈ K \ I) (hpq : p ≠ q)
    (hpR : p ∈ R) (hqR : q ∈ R)
    (hGood : ∀ z ∈ K \ I, ∀ a ∉ H, G.Adj z a → Bare G z a)
    (hIndR : G.IsIndepSet R)
    (hZeroR : (∑ a ∈ (univ \ H) \ R, (bareContacts G R a - 2)) = 0)
    (hl : l ∈ I \ K) (hlu : Bare G u l) (hup : Bare G u p) (huq : Bare G u q) : False := by
  classical
  obtain ⟨hKeep, hDiscard, hAllHigh⟩ := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  obtain ⟨pair, hPair, hCover⟩ := ordinary_saturated_terminal_pairing hChain hGain
  have hLow (a : Fin n) (ha : a ∈ I \ K) : a ∉ H := fun hz =>
    (mem_sdiff.mp ha).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp ha).1, hz⟩))
  obtain ⟨lp, ⟨hlp, hplp⟩, _⟩ := hCover p hpNew
  obtain ⟨lq, ⟨hlq, hqlq⟩, _⟩ := hCover q hqNew
  have hDifferent : lp ≠ lq := by
    intro he
    have hqAtP : q ∈ pair lp := he.symm ▸ hqlq
    have hP := hGood p hpNew lp (hLow lp hlp) ((hPair lp hlp).2.2 p hplp)
    have hQ := hGood q hqNew lp (hLow lp hlp) ((hPair lp hlp).2.2 q hqAtP)
    have hX := hOld lp (mem_sdiff.mp hlp).1
    have hxp : x ≠ p := fun hEq => hxNew (hEq.symm ▸ hpNew)
    have hxq : x ≠ q := fun hEq => hxNew (hEq.symm ▸ hqNew)
    refine zero_omitted_low_excess_excludes_three_mask_contacts
      (T := ({x, p, q} : Finset (Fin n))) hIndR hZeroR (hLow lp hlp) ?_ ?_ ?_
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxR
      · exact mem_inter.mpr ⟨hpR, hAllHigh hpNew⟩
      · exact mem_inter.mpr ⟨hqR, hAllHigh hqNew⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_bareHighMask.mpr ⟨(mem_inter.mp hxR).2, cycle_full_bare_reverse hX⟩
      · exact mem_bareHighMask.mpr ⟨hAllHigh hpNew, cycle_full_bare_reverse hP⟩
      · exact mem_bareHighMask.mpr ⟨hAllHigh hqNew, cycle_full_bare_reverse hQ⟩
    · simp [hxp, hxq, hpq]
  have hBoth : I \ K = {lp, lq} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · simpa [hDifferent] using (le_of_eq (show (I \ K).card = 2 from hDiscard))
  rw [hBoth, mem_insert, mem_singleton] at hl
  rcases hl with he | he
  · exact hlu.2 ⟨p, hup.1.symm, he.symm ▸ (hPair lp hlp).2.2 p hplp⟩
  · exact hlu.2 ⟨q, huq.1.symm, he.symm ▸ (hPair lq hlq).2.2 q hqlq⟩

end Erdos151.Order67
