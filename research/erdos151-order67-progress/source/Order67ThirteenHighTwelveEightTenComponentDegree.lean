import Order67ThirteenHighTwelveEightTenLocator

/-! The internal bare degree is bounded by the numerical path/cycle label. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem eight_ten_component_internal_degree_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (hSep : ∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val)
    (c : Fin k) (i : Fin (size c)) :
    bareContacts G (eightTenHighs G H) (e ⟨c,i⟩).val ≤
      eightTenDegreeAt (List.ofFn (fun j => (size j,cycle j))) (finSigmaFinEquiv (n := size) ⟨c,i⟩).val := by
  let P := eightTenHighs G H
  let p := (e ⟨c,i⟩).val
  let R := P.filter (Bare G p)
  have h2 : R.card ≤ 2 := by
    have hSub := card_le_card (filter_subset_filter (Bare G p) (show P ⊆ H from filter_subset _ _))
    change R.card ≤ bareContacts G H p at hSub
    obtain ⟨_,hc,hb⟩ := mem_filter.mp (e ⟨c,i⟩).property
    obtain ⟨hAdd,hE⟩ := bare_row_cut (G := G) (H := H) p
    change ElevenHighThirteen.spokes G H p = 8 at hc
    change bareDegree G p = 10 at hb
    omega
  have hLoc := eight_ten_locate_sigma_label size cycle c i 0
  simp only [Nat.zero_add] at hLoc
  change R.card ≤ _
  unfold eightTenDegreeAt eightTenComponentLocate
  rw [hLoc]
  by_cases hCycle : cycle c = true
  · simpa [hCycle] using h2
  have hCycleFalse : cycle c = false := Bool.eq_false_iff.mpr hCycle
  simp only [hCycleFalse,Bool.false_eq_true,if_false]
  have hNeighbor (x : Fin 67) (hx : x ∈ R) : ∃ j : Fin (size c), x = (e ⟨c,j⟩).val ∧
      (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    obtain ⟨hxP,hpx⟩ := mem_filter.mp hx
    obtain ⟨⟨d,j⟩,he⟩ := e.surjective ⟨x,hxP⟩
    have hxEq := congrArg Subtype.val he
    change (e ⟨d,j⟩).val = x at hxEq
    have hb : Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val := hxEq.symm ▸ hpx
    have hcd : c = d := by
      by_contra hn
      exact hSep c d i j hn hb
    subst d
    refine ⟨j,hxEq.symm,?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (by simpa [hCycleFalse] using (hAdj c i j h).mp hb)
    · subst j
      exact (hb.1.ne rfl).elim
    · exact Or.inr (by simpa [hCycleFalse] using (hAdj c j i h).mp (flipBare hb))
  split
  · rename_i hOne
    have hEmpty : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j,_,hj⟩ := hNeighbor x hx
      have hi := i.isLt
      have hj' := j.isLt
      omega
    simp [hEmpty]
  · rename_i hMany
    split
    · rename_i hEnd
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨j,rfl,hj⟩ := hNeighbor x hx
      obtain ⟨l,rfl,hl⟩ := hNeighbor y hy
      have hj' := j.isLt
      have hl' := l.isLt
      have he : j = l := Fin.ext (by omega)
      rw [he]
    · exact h2

#print axioms eight_ten_component_internal_degree_cap
end Erdos151.Order67.RankTwelveCrossing
