import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! The leaf alternative for a rank-twelve P–A support. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem leaf_support_impossible
    {G : SimpleGraph (Fin 67)} {H A S : Finset (Fin 67)} {p x : Fin 67}
    (hH : H.card = 13) (hAH : A ⊆ H) (hA7 : 7 ≤ A.card) (hA9 : A.card ≤ 9)
    (hpH : p ∈ H) (hxH : x ∈ H) (hpA : p ∉ A) (hxA : x ∉ A) (hpx : p ≠ x)
    (hSA : S ⊆ A) (hS4 : S.card = 4)
    (hp5 : bareContacts G H p = 5) (hx1 : bareContacts G H x = 1)
    (hADeg : ∀ v ∈ A, bareContacts G H v = 2)
    (hInd : G.IsIndepSet (↑(insert p (insert x S) : Finset _) : Set _))
    (hLower : ∀ v ∈ H \ insert p (insert x S), 2 ≤ bareContacts G (insert p (insert x S)) v)
    (hNeighbor : ∀ v ∈ H \ (insert p (insert x S) ∪ A),
      (∃ a ∈ S, Bare G v a) → bareContacts G H v = 5) : False := by
  let X := insert p (insert x S)
  let D := H \ (X ∪ A)
  have hpS : p ∉ S := fun h => hpA (hSA h)
  have hxS : x ∉ S := fun h => hxA (hSA h)
  have hpXS : p ∉ insert x S := by simp [hpx, hpS]
  have hXH : X ⊆ H := insert_subset hpH (insert_subset hxH (hSA.trans hAH))
  have hXCard : X.card = 6 := by
    dsimp only [X]
    rw [card_insert_of_notMem hpXS, card_insert_of_notMem hxS, hS4]
  have hOutCard : (H \ X).card = 7 := by rw [card_sdiff_of_subset hXH, hH, hXCard]
  have hXUnion : X ∪ A = insert p (insert x A) := by
    ext v
    simp only [X, mem_insert, mem_union]
    constructor
    · rintro ((rfl | rfl | hS) | hA)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hSA hS))
      · exact Or.inr (Or.inr hA)
    · tauto
  have hDCard : D.card = 13 - (A.card + 2) := by
    dsimp only [D]
    rw [card_sdiff_of_subset (union_subset hXH hAH), hH, hXUnion,
      card_insert_of_notMem (by simp [hpx, hpA]), card_insert_of_notMem hxA]
  have hDSmall : D.card ≤ 4 := by omega
  have hDOut (v : Fin 67) (hv : v ∈ D) : v ∈ H \ X :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)⟩
  have hTotal : (∑ v ∈ H \ X, bareContacts G X v) = 14 := by
    rw [sum_outside_contacts (X := X) hInd]
    dsimp only [X]
    have hSumS : (∑ v ∈ S, bareContacts G H v) = 8 := by
      rw [show (∑ v ∈ S, bareContacts G H v) = ∑ _v ∈ S, (2 : ℕ) from
        sum_congr rfl fun v hv => hADeg v (hSA hv)]
      simp [hS4]
    rw [sum_insert hpXS, sum_insert hxS, hp5, hx1, hSumS]
    decide
  have hCol (v : Fin 67) (hv : v ∈ H \ X) : bareContacts G X v = 2 :=
    column_eq_two (U := H \ X) (f := bareContacts G X) hLower (by omega) hv
  have hBad (v : Fin 67) (hv : v ∈ D) (hm : ¬ ∃ a ∈ S, Bare G v a) : Bare G x v := by
    have hh : X.filter (Bare G v) ⊆ {p, x} := by
      intro a ha
      obtain ⟨haX, hva⟩ := mem_filter.mp ha
      simp only [X, mem_insert] at haX
      rcases haX with rfl | rfl | haS
      · simp
      · simp
      · exact (hm ⟨a, haS, hva⟩).elim
    have hEq : X.filter (Bare G v) = {p, x} := by
      apply eq_of_subset_of_card_le hh
      have hc : (X.filter (Bare G v)).card = 2 := hCol v (hDOut v hv)
      simp [hc, hpx]
    exact flipBare (mem_filter.mp (hEq.symm ▸ (by simp : x ∈ ({p, x} : Finset _)))).2
  let M := D.filter fun v => ¬ ∃ a ∈ S, Bare G v a
  let P := D.filter fun v => ∃ a ∈ S, Bare G v a
  have hMCard : M.card ≤ 1 := by
    have hSub : M ⊆ H.filter (Bare G x) := fun v hv =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,
        hBad v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩
    exact (card_le_card hSub).trans_eq hx1
  have hSplit : P.card + M.card = D.card := by
    exact card_filter_add_card_filter_not _
  have hGood (v : Fin 67) (hv : v ∈ P) : 3 ≤ bareContacts G D v := by
    obtain ⟨hvD, hvA⟩ := mem_filter.mp hv
    have hDeg := hNeighbor v hvD hvA
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) v
    rw [inter_eq_right.mpr hXH, hCol v (hDOut v hvD), hDeg] at hPart
    have hSub : (H \ X).filter (Bare G v) ⊆ D.filter (Bare G v) := by
      intro a ha
      obtain ⟨haOut, hva⟩ := mem_filter.mp ha
      obtain ⟨haH, haX⟩ := mem_sdiff.mp haOut
      have haA : a ∉ A := fun haA =>
        (mem_sdiff.mp (hDOut v hvD)).2
          (omitted_a_neighbor_mem hXH hLower hAH hADeg haA haX
            (mem_sdiff.mp hvD).1 (flipBare hva))
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haH, by simpa using And.intro haX haA⟩, hva⟩
    have hLe := card_le_card hSub
    change bareContacts G (H \ X) v ≤ bareContacts G D v at hLe
    omega
  have hall (v : Fin 67) (hv : v ∈ P) : D.erase v = D.filter (Bare G v) := by
    have hvD : v ∈ D := (mem_filter.mp hv).1
    apply (eq_of_subset_of_card_le (s := D.filter (Bare G v)) (t := D.erase v) _ _).symm
    · intro w hw
      exact mem_erase.mpr ⟨(mem_filter.mp hw).2.1.ne.symm, (mem_filter.mp hw).1⟩
    · have hc := card_erase_of_mem hvD
      have hg : 3 ≤ (D.filter (Bare G v)).card := hGood v hv
      omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < P.card by omega)
  have hD4 : D.card = 4 := by
    have ha := congrArg Finset.card (hall v hv)
    rw [card_erase_of_mem (mem_filter.mp hv).1] at ha
    have hg : 3 ≤ (D.filter (Bare G v)).card := hGood v hv
    omega
  obtain ⟨u, w, hu, hw, huw⟩ := one_lt_card_iff.mp (show 1 < P.card by omega)
  have huD : u ∈ D := (mem_filter.mp hu).1
  have hwD : w ∈ D := (mem_filter.mp hw).1
  have hwErase : w ∈ D.erase u := mem_erase.mpr ⟨huw.symm, hwD⟩
  have hRest : ((D.erase u).erase w).card = 2 := by
    rw [card_erase_of_mem hwErase, card_erase_of_mem huD, hD4]
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((D.erase u).erase w).card by omega)
  have hzU := (mem_erase.mp hz).2
  have hzW : z ∈ D.erase w :=
    mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_erase.mp hzU).2⟩
  rw [hall u hu] at hwErase hzU
  rw [hall w hw] at hzW
  exact (mem_filter.mp hwErase).2.2
    ⟨z, (mem_filter.mp hzU).2.1.symm, (mem_filter.mp hzW).2.1.symm⟩

#print axioms leaf_support_impossible
end Erdos151.Order67.RankTwelveCrossing
