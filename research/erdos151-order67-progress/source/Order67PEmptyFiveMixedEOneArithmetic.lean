import Order67PEmptyFiveMixedEOneTopology

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset Classical

/-- A three term sum with one ten and two nines. -/
theorem eOne_three_term_sum {α : Type} [DecidableEq α] (Y : Finset α)
    (d : α) (f : α → Nat) (hcard : Y.card = 3) (hd : d ∈ Y)
    (hdval : f d = 10)
    (hrest : ∀ x ∈ Y, x ≠ d → f x = 9) : (∑ x ∈ Y, f x) = 28 := by
  have hEraseCard : (Y.erase d).card = 2 := by
    rw [card_erase_of_mem hd, hcard]
  have hRestSum : (∑ x ∈ Y.erase d, f x) = 18 := by
    have hEq : (∑ x ∈ Y.erase d, f x) = ∑ x ∈ Y.erase d, (9 : Nat) := by
      apply sum_congr rfl
      intro x hx
      exact hrest x (mem_of_mem_erase hx) (mem_erase.mp hx).1
    rw [hEq, sum_const, smul_eq_mul, hEraseCard]
  have hSplit := sum_sdiff (f := f) (show ({d} : Finset α) ⊆ Y from singleton_subset_iff.mpr hd)
  have hErase : Y.erase d = Y \ {d} := by ext x; simp [and_comm]
  rw [← hErase] at hSplit
  have hSplit' : (∑ x ∈ Y.erase d, f x) + f d = ∑ x ∈ Y, f x := by
    simpa [hd] using hSplit
  rw [hRestSum, hdval] at hSplit'
  omega

/-- Four distinct nonroot leaves cannot be covered by three low vertices if
each low is adjacent to the root and to at most one other leaf. -/
theorem eOne_five_leaf_incidence_impossible {α β : Type} [DecidableEq α]
    [DecidableEq β] (U : Finset α) (D : Finset β) (u : α)
    (R : α → β → Prop) (hU : U.card = 5) (hu : u ∈ U)
    (hD : D.card = 3) (hRoot : ∀ d ∈ D, R u d)
    (hLeaf : ∀ w ∈ U, w ≠ u → ∃ d ∈ D, R w d)
    (hCap : ∀ d ∈ D, (U.filter fun w => R w d).card ≤ 2) : False := by
  classical
  let V := U.erase u
  have hVcard : V.card = 4 := by simp [V, hu, hU]
  have hWitness (w : α) (hw : w ∈ V) : ∃ d ∈ D, R w d := by
    exact hLeaf w (mem_erase.mp hw).2 (mem_erase.mp hw).1
  let f : α → β := fun w =>
    if hw : w ∈ V then Classical.choose (hWitness w hw)
    else Classical.choose (by simpa [hD] using (show ∃ d ∈ D, True from by
      obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < D.card)
      exact ⟨d, hd, trivial⟩))
  have hfD (w : α) (hw : w ∈ V) : f w ∈ D := by
    simp [f, hw]
    exact (Classical.choose_spec (hWitness w hw)).1
  have hfR (w : α) (hw : w ∈ V) : R w (f w) := by
    simp [f, hw]
    exact (Classical.choose_spec (hWitness w hw)).2
  have hInj : Set.InjOn f (↑V : Set α) := by
    intro w hw v hv he
    by_contra hne
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hvu : v ≠ u := (mem_erase.mp hv).1
    let T : Finset α := insert u (insert w ({v} : Finset α))
    have hwNotV : w ∉ ({v} : Finset α) := by simpa using hne
    have huNotTail : u ∉ insert w ({v} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hwu, Ne.symm hvu⟩
    have hTcard : T.card = 3 := by
      change (insert u (insert w ({v} : Finset α))).card = 3
      rw [card_insert_of_notMem huNotTail, card_insert_of_notMem hwNotV, card_singleton]
    have hTsub : T ⊆ U.filter fun x => R x (f w) := by
      intro x hx
      change x ∈ insert u (insert w ({v} : Finset α)) at hx
      rcases mem_insert.mp hx with hxu | hx
      · subst x
        exact mem_filter.mpr ⟨hu, hRoot (f w) (hfD w hw)⟩
      rcases mem_insert.mp hx with hxw | hx
      · subst x
        exact mem_filter.mpr ⟨(mem_erase.mp hw).2, hfR w hw⟩
      · have hUv := (mem_erase.mp hv).2
        have hRv := hfR v hv
        rw [← he] at hRv
        have hxv : x = v := Finset.mem_singleton.mp hx
        subst x
        exact mem_filter.mpr ⟨hUv, hRv⟩
    have hCard := card_le_card hTsub
    rw [hTcard] at hCard
    have hCap' := hCap (f w) (hfD w hw)
    omega
  have hCardInj := card_le_card_of_injOn f (fun w hw => hfD w hw) hInj
  rw [hVcard, hD] at hCardInj
  omega

end Erdos151.Order67.ThirteenHighThirteen

#print axioms Erdos151.Order67.ThirteenHighThirteen.eOne_three_term_sum
#print axioms Erdos151.Order67.ThirteenHighThirteen.eOne_five_leaf_incidence_impossible
