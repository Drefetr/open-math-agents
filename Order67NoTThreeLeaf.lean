import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Projected arithmetic and terminal residue for the no-T, three-leaf row. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

private theorem bare_symm_local {n : Nat} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwa, hwb⟩ => h.2 ⟨w, hwb, hwa⟩⟩

/-- The seven choices have raw grade floor 63. With three grade-nine leaves,
four non-T choices capped at nine, and total c-budget 28 over four choices
capped at seven, all selected grades and c-values are forced to their caps. -/
theorem no_t_three_leaf_rank_arithmetic {α : Type} [DecidableEq α]
    (A M : Finset α) (grade c : α → Nat) (excess : Nat)
    (hDisj : Disjoint A M) (hACard : A.card = 3) (hMCard : M.card = 4)
    (hLeafGrade : ∀ a ∈ A, grade a = 9)
    (hGradeCap : ∀ m ∈ M, grade m ≤ 9)
    (hGradeFloor : 63 ≤ ∑ z ∈ A ∪ M, grade z)
    (hRawCap : (∑ z ∈ A ∪ M, grade z) + excess ≤ 63)
    (hcCap : ∀ m ∈ M, c m ≤ 7)
    (hcFloor : 28 ≤ ∑ m ∈ M, c m) :
    (∀ z ∈ A ∪ M, grade z = 9) ∧ excess = 0 ∧ (∀ m ∈ M, c m = 7) := by
  have hGradeTotal : (∑ z ∈ A ∪ M, grade z) = 63 := by omega
  have hASum : (∑ a ∈ A, grade a) = 27 := by
    calc
      _ = ∑ _a ∈ A, (9 : Nat) := sum_congr rfl hLeafGrade
      _ = 27 := by simp [hACard]
  have hMSum : (∑ m ∈ M, grade m) = 36 := by
    have hSplit : (∑ z ∈ A ∪ M, grade z) =
        (∑ a ∈ A, grade a) + (∑ m ∈ M, grade m) := by
      rw [sum_union hDisj]
    rw [hGradeTotal, hASum] at hSplit
    omega
  have hExcess : excess = 0 := by omega
  have hGradeAllM : ∀ m ∈ M, grade m = 9 := by
    intro m hm
    by_contra hNe
    have hLt : grade m < 9 := by have := hGradeCap m hm; omega
    have hStrict := sum_lt_sum hGradeCap ⟨m, hm, hLt⟩
    have hConst : (∑ _m ∈ M, (9 : Nat)) = 36 := by simp [hMCard]
    rw [hMSum, hConst] at hStrict
    omega
  have hGradeAll : ∀ z ∈ A ∪ M, grade z = 9 := by
    intro z hz
    rcases mem_union.mp hz with hzA | hzM
    · exact hLeafGrade z hzA
    · exact hGradeAllM z hzM
  have hcSum : (∑ m ∈ M, c m) = 28 := by
    have hUpper : (∑ m ∈ M, c m) ≤ ∑ _m ∈ M, (7 : Nat) := sum_le_sum hcCap
    have hConst : (∑ _m ∈ M, (7 : Nat)) = 28 := by simp [hMCard]
    omega
  have hcAll : ∀ m ∈ M, c m = 7 := by
    intro m hm
    by_contra hNe
    have hLt : c m < 7 := by have := hcCap m hm; omega
    have hStrict := sum_lt_sum hcCap ⟨m, hm, hLt⟩
    have hConst : (∑ _m ∈ M, (7 : Nat)) = 28 := by simp [hMCard]
    rw [hcSum, hConst] at hStrict
    omega
  exact ⟨hGradeAll, hExcess, hcAll⟩

/-- A zero total off-center excess means each omitted high receives at most
two contacts from the selected row. -/
theorem zero_offcenter_excess_gives_contact_cap {α : Type} [DecidableEq α]
    (O : Finset α) (contact : α → Nat)
    (hExcess : (∑ z ∈ O, (contact z - 2)) = 0) :
    ∀ z ∈ O, contact z ≤ 2 := by
  intro z hz
  have hTerm : contact z - 2 ≤ ∑ w ∈ O, (contact w - 2) :=
    Finset.single_le_sum (fun w hw => Nat.zero_le (contact w - 2)) hz
  rw [hExcess] at hTerm
  omega

/-- In a four-vertex omitted residue, if every omitted vertex receives exactly
two bare contacts from the selected support and E has five high neighbors,
then E is adjacent to the other three omitted vertices. They have degree
three, since no two of them can be joined by a bare edge through common
neighbor E. Thus at most one omitted vertex can require high degree at least
four. -/
theorem no_t_three_leaf_grade_ten_residue {n : Nat} {G : SimpleGraph (Fin n)}
    (H S Z : Finset (Fin n)) (E : Fin n) (grade : Fin n → Nat)
    (hHS : H = S ∪ Z) (hDisj : Disjoint S Z) (hZ : Z.card = 4)
    (hCross : ∀ z ∈ Z, (S.filter (Bare G z)).card = 2)
    (hE : E ∈ Z) (hEDegree : bareContacts G H E = 5)
    (hGradeLower : ∀ z ∈ Z, grade z = 10 → 4 ≤ bareContacts G H z) :
    (∀ z ∈ Z \ {E}, Bare G E z) ∧
    (∀ z ∈ Z \ {E}, bareContacts G H z = 3) ∧
    (∀ z ∈ Z, grade z = 10 → z = E) := by
  have hES : (S.filter (Bare G E)).card = 2 := hCross E hE
  have hEZ : (Z.filter (Bare G E)).card = 3 := by
    have hSplit : bareContacts G H E =
        (S.filter (Bare G E)).card + (Z.filter (Bare G E)).card := by
      unfold bareContacts
      rw [hHS, filter_union,
        card_union_of_disjoint (hDisj.mono (filter_subset _ _) (filter_subset _ _))]
    rw [hEDegree, hES] at hSplit
    omega
  have hEFilterSub : Z.filter (Bare G E) ⊆ Z.erase E := by
    intro z hz
    have hzZ := (mem_filter.mp hz).1
    have hzBare := (mem_filter.mp hz).2
    exact mem_erase.mpr ⟨by
      intro h
      subst z
      exact G.irrefl hzBare.1, hzZ⟩
  have hEFilterEq : Z.filter (Bare G E) = Z.erase E :=
    eq_of_subset_of_card_le hEFilterSub (by rw [card_erase_of_mem hE, hZ]; omega)
  have hENeighbors : ∀ z ∈ Z.erase E, Bare G E z := by
    intro z hz
    have hzMem : z ∈ Z.filter (Bare G E) := by rw [hEFilterEq]; exact hz
    exact (mem_filter.mp hzMem).2
  have hNoResidueEdge (z w : Fin n) (hz : z ∈ Z.erase E) (hw : w ∈ Z.erase E) :
      ¬ Bare G z w := by
    intro hzw
    have hzE := hENeighbors z hz
    have hwE := hENeighbors w hw
    exact hzw.2 ⟨E, hzE.1, hwE.1⟩
  have hDegree3 : ∀ z ∈ Z.erase E, bareContacts G H z = 3 := by
    intro z hz
    have hzCross := hCross z (mem_of_mem_erase hz)
    have hzE := hENeighbors z hz
    have hHsplit : bareContacts G H z =
        (S.filter (Bare G z)).card + (Z.filter (Bare G z)).card := by
      unfold bareContacts
      rw [hHS, filter_union,
        card_union_of_disjoint (hDisj.mono (filter_subset _ _) (filter_subset _ _))]
    have hZdegree : (Z.filter (Bare G z)).card = 1 := by
      have hSub : Z.filter (Bare G z) ⊆ {E} := by
        intro w hw
        have hwZ := (mem_filter.mp hw).1
        have hwBare := (mem_filter.mp hw).2
        by_contra hne
        have hwNe : w ≠ E := by simpa using hne
        have hwErase : w ∈ Z.erase E := mem_erase.mpr ⟨hwNe, hwZ⟩
        exact hNoResidueEdge z w hz hwErase hwBare
      have hEIn : E ∈ Z.filter (Bare G z) := by
        apply mem_filter.mpr
        refine ⟨hE, ?_⟩
        exact bare_symm_local hzE
      have hEq : Z.filter (Bare G z) = {E} := by
        apply Finset.Subset.antisymm hSub
        intro w hw
        simp only [mem_singleton] at hw
        subst w
        exact hEIn
      rw [hEq]
      simp
    rw [hHsplit, hzCross, hZdegree]
  have hOnlyE : ∀ z ∈ Z, grade z = 10 → z = E := by
    intro z hz hzGrade
    by_contra hne
    have hzErase : z ∈ Z.erase E := mem_erase.mpr ⟨hne, hz⟩
    have hLo := hGradeLower z hz hzGrade
    rw [hDegree3 z hzErase] at hLo
    omega
  exact ⟨(fun z hz => hENeighbors z (mem_erase.mpr ⟨by
      have hz' := (mem_sdiff.mp hz).2
      simpa using hz', (mem_sdiff.mp hz).1⟩)),
    (fun z hz => hDegree3 z (mem_erase.mpr ⟨by
      have hz' := (mem_sdiff.mp hz).2
      simpa using hz', (mem_sdiff.mp hz).1⟩)), hOnlyE⟩

/-- The residue argument also applies when omitted leaves sit outside
the seven-choice support and four-vertex nonmark residue. If they have no
bare contacts to the residue, bare degrees measured in all highs equal those
measured in `S ∪ Z`. -/
theorem no_t_three_leaf_omitted_v_grade_ten_unique {n : Nat} {G : SimpleGraph (Fin n)}
    (H S Z O : Finset (Fin n)) (E : Fin n) (grade : Fin n → Nat)
    (hH : H = (S ∪ Z) ∪ O) (hSZ : Disjoint S Z)
    (hZ : Z.card = 4)
    (hCross : ∀ z ∈ Z, (S.filter (Bare G z)).card = 2)
    (hE : E ∈ Z) (hEDegree : bareContacts G H E = 5)
    (hNoOmittedLeafAdj : ∀ z ∈ Z, ∀ o ∈ O, ¬ Bare G z o)
    (hGradeLower : ∀ z ∈ Z, grade z = 10 → 4 ≤ bareContacts G H z) :
    (∀ z ∈ Z \ {E}, bareContacts G H z = 3) ∧
    (∀ z ∈ Z, grade z = 10 → z = E) := by
  have hDegreeEq (z : Fin n) (hz : z ∈ Z) :
      bareContacts G H z = bareContacts G (S ∪ Z) z := by
    have hFilterEq : H.filter (Bare G z) = (S ∪ Z).filter (Bare G z) := by
      ext w
      rw [hH]
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(hwS | hwZ) | hwO, hwBare⟩
        · exact ⟨Or.inl hwS, hwBare⟩
        · exact ⟨Or.inr hwZ, hwBare⟩
        · exact False.elim (hNoOmittedLeafAdj z hz w hwO hwBare)
      · rintro ⟨hwSZ, hwBare⟩
        exact ⟨Or.inl hwSZ, hwBare⟩
    unfold bareContacts
    rw [hFilterEq]
  have hEDegreeCore : bareContacts G (S ∪ Z) E = 5 := by
    rw [← hDegreeEq E hE]
    exact hEDegree
  have hGradeLowerCore : ∀ z ∈ Z, grade z = 10 →
      4 ≤ bareContacts G (S ∪ Z) z := by
    intro z hz hgrade
    rw [← hDegreeEq z hz]
    exact hGradeLower z hz hgrade
  obtain ⟨_, hCoreDegree3, hOnlyE⟩ := no_t_three_leaf_grade_ten_residue
    (S ∪ Z) S Z E grade rfl hSZ hZ hCross hE hEDegreeCore hGradeLowerCore
  constructor
  · intro z hz
    rw [hDegreeEq z (mem_sdiff.mp hz).1]
    exact hCoreDegree3 z hz
  · exact hOnlyE

end Erdos151.Order67
