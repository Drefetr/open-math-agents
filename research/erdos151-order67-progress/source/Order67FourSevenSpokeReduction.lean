import Order67BarePacking

/-! Retained exclusive lows and the reduced incidence set for seven-spoke marks. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A lower bound on the chosen high deficit limits how many of the five
retained lows at a marked eleven can have a second bare high contact. -/
theorem exclusive_lows_of_marked_eleven (deficitBound : ℕ)
    {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11) (hHighCard : (I ∩ H).card = 6)
    (hHCard : H.card = 14) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : deficitBound ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    1 + deficitBound ≤ ((I \ H).filter (fun l => bareContacts G H l = 1)).card := by
  classical
  let L := I \ H
  let S := I ∩ H
  let Y := H \ I
  have hLCard : L.card = 5 := by
    have hSize := card_sdiff_add_card_inter I H
    change L.card + (I ∩ H).card = I.card at hSize
    omega
  have hYCard : Y.card = 8 := by
    have hSize := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hSize
    change Y.card + (I ∩ H).card = H.card at hSize
    omega
  have hSpokeSum :
      (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) = 42 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (7 : ℕ) := sum_congr rfl fun x hx => by
        have := hSpokes x hx
        omega
      _ = 42 := by simp [S, hHighCard]
  have hBudget := effective_sum_add_low_contacts_to_highs_le (G := G) hI hLow
  change (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
      ∑ y ∈ Y, bareContacts G L y ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card at hBudget
  have hDeficit' : deficitBound ≤ ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) := hDeficit
  have hTotal : deficitBound + (∑ l ∈ L, bareContacts G H l) ≤ 9 := by
    have hAll : (∑ y ∈ Y, bareContacts G L y) = ∑ y ∈ H, bareContacts G L y := by
      apply sum_subset sdiff_subset
      intro y hy hyOut
      have hyI : y ∈ I := by
        by_contra h
        exact hyOut (mem_sdiff.mpr ⟨hy, h⟩)
      unfold bareContacts
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl hBare
      exact hI hyI (mem_sdiff.mp hl).1 hBare.1.ne hBare.1
    rw [sum_bareContacts_comm, ← hAll]
    omega
  let oneContact (l : Fin n) := bareContacts G H l = 1
  have hPointwise (l : Fin n) (hl : l ∈ L) :
      1 + (if oneContact l then 0 else 1) ≤ bareContacts G H l := by
    have hBare := hOld l hl
    have hPositive : 0 < bareContacts G H l := by
      exact card_pos.mpr ⟨mark, mem_filter.mpr
        ⟨hMark, ⟨hBare.1.symm, fun ⟨w, hwl, hwm⟩ => hBare.2 ⟨w, hwm, hwl⟩⟩⟩⟩
    by_cases h : oneContact l
    · simpa only [if_pos h, add_zero] using (Nat.succ_le_of_lt hPositive)
    · have hNot : bareContacts G H l ≠ 1 := h
      simp only [h, if_false]
      omega
  have hCount : deficitBound + (L.card + (L.filter fun l => ¬ oneContact l).card) ≤ 9 := by
    have hSum := (Nat.add_le_add_left (sum_le_sum (s := L) hPointwise) deficitBound).trans hTotal
    have hIndicators : (∑ l ∈ L, if oneContact l then (0 : ℕ) else 1) =
        (L.filter fun l => ¬ oneContact l).card := by
      calc
        _ = ∑ l ∈ L, if ¬ oneContact l then (1 : ℕ) else 0 :=
          sum_congr rfl fun l _ => by by_cases h : oneContact l <;> simp [h]
        _ = ∑ _l ∈ L.filter (fun l => ¬ oneContact l), (1 : ℕ) := by rw [sum_filter]
        _ = _ := by simp
    rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hIndicators] at hSum
  have hSplit := card_filter_add_card_filter_not (s := L) oneContact
  change 1 + deficitBound ≤ (L.filter oneContact).card
  omega

/-- A chosen high deficit of at least three leaves at least four exclusive
old lows at the mark. -/
theorem four_exclusive_lows_of_marked_eleven {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11) (hHighCard : (I ∩ H).card = 6)
    (hHCard : H.card = 14) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : 3 ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    4 ≤ ((I \ H).filter (fun l => bareContacts G H l = 1)).card :=
  exclusive_lows_of_marked_eleven 3 hI hICard hHighCard hHCard
    hMark hOld hLow hSpokes hDeficit hFloor

open Classical in
/-- Reserve the same number of exclusive lows at each seven-spoke mark.
The remaining set preserves the exact incidence count at each mark. -/
theorem exists_marked_incidence_remainder_with_reserve (reserve : ℕ)
    {H M : Finset (Fin n)}
    (hM : M ⊆ H) (hOld : ∀ m ∈ M, bareContacts G (univ \ H) m = 7)
    (hExclusive : ∀ m ∈ M, reserve ≤
      (((univ \ H).filter (Bare G m)).filter (fun l => bareContacts G H l = 1)).card) :
    ∃ kept : Finset (Fin n), kept ⊆ univ \ H ∧ kept.card ≤ (7 - reserve) * M.card ∧
      (∀ l ∈ kept, ∃ m ∈ M, Bare G m l) ∧
      (∀ m ∈ M, bareContacts G kept m = 7 - reserve) ∧
      ∀ l ∈ univ \ H, l ∉ kept → (∃ m ∈ M, Bare G m l) → bareContacts G H l = 1 := by
  classical
  let old (m : Fin n) := (univ \ H).filter (Bare G m)
  have hPick (m : Fin n) : ∃ chosen : Finset (Fin n), m ∈ M →
      chosen ⊆ (old m).filter (fun l => bareContacts G H l = 1) ∧ chosen.card = reserve := by
    by_cases hm : m ∈ M
    · obtain ⟨chosen, hSub, hCard⟩ := exists_subset_card_eq (hExclusive m hm)
      exact ⟨chosen, fun _ => ⟨hSub, hCard⟩⟩
    · exact ⟨∅, fun h => (hm h).elim⟩
  choose reserved hReserved using hPick
  let associated := (univ \ H).filter (fun l => ∃ m ∈ M, Bare G m l)
  let omitted := M.biUnion reserved
  let kept := associated \ omitted
  have hUnique {a b l : Fin n} (ha : a ∈ H) (hb : b ∈ H)
      (hal : Bare G a l) (hbl : Bare G b l) (hl : bareContacts G H l = 1) : a = b := by
    have hCard : (H.filter (Bare G l)).card ≤ 1 := hl.le
    exact card_le_one_iff.mp hCard
      (mem_filter.mpr ⟨ha, ⟨hal.1.symm, fun ⟨w, hwl, hwa⟩ => hal.2 ⟨w, hwa, hwl⟩⟩⟩)
      (mem_filter.mpr ⟨hb, ⟨hbl.1.symm, fun ⟨w, hwl, hwb⟩ => hbl.2 ⟨w, hwb, hwl⟩⟩⟩)
  have hFiber (m : Fin n) (hm : m ∈ M) : kept.filter (Bare G m) = old m \ reserved m := by
    ext l
    constructor
    · intro hl
      obtain ⟨hKept, hBare⟩ := mem_filter.mp hl
      obtain ⟨hAssociated, hOmitted⟩ := mem_sdiff.mp hKept
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hAssociated).1, hBare⟩,
        fun h => hOmitted (mem_biUnion.mpr ⟨m, hm, h⟩)⟩
    · intro hl
      obtain ⟨hOldLow, hReservedNot⟩ := mem_sdiff.mp hl
      obtain ⟨hLow, hBare⟩ := mem_filter.mp hOldLow
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hLow, m, hm, hBare⟩, ?_⟩, hBare⟩
      intro hOmitted
      obtain ⟨a, ha, hla⟩ := mem_biUnion.mp hOmitted
      obtain ⟨hOldA, hOne⟩ := mem_filter.mp ((hReserved a ha).1 hla)
      have he := hUnique (hM hm) (hM ha) hBare (mem_filter.mp hOldA).2 hOne
      exact hReservedNot (he.symm ▸ hla)
  have hContacts (m : Fin n) (hm : m ∈ M) : bareContacts G kept m = 7 - reserve := by
    have hSub : reserved m ⊆ old m := (hReserved m hm).1.trans (filter_subset _ _)
    have hOldCard : (old m).card = 7 := hOld m hm
    change (kept.filter (Bare G m)).card = 7 - reserve
    rw [hFiber m hm, card_sdiff_of_subset hSub, hOldCard, (hReserved m hm).2]
  have hSize : kept.card ≤ (7 - reserve) * M.card := by
    have hWeighted (l : Fin n) (hl : l ∈ kept) : 1 ≤ bareContacts G M l := by
      obtain ⟨m, hm, hBare⟩ := (mem_filter.mp (mem_sdiff.mp hl).1).2
      exact card_pos.mpr ⟨m, mem_filter.mpr
        ⟨hm, ⟨hBare.1.symm, fun ⟨w, hwl, hwm⟩ => hBare.2 ⟨w, hwm, hwl⟩⟩⟩⟩
    calc
      kept.card = ∑ _l ∈ kept, (1 : ℕ) := by simp
      _ ≤ ∑ l ∈ kept, bareContacts G M l := sum_le_sum hWeighted
      _ = ∑ m ∈ M, bareContacts G kept m := sum_bareContacts_comm kept M
      _ = (7 - reserve) * M.card := by rw [sum_congr rfl hContacts]; simp [Nat.mul_comm]
  refine ⟨kept, fun _ hl => (mem_filter.mp (mem_sdiff.mp hl).1).1, hSize,
    fun _ hl => (mem_filter.mp (mem_sdiff.mp hl).1).2, hContacts, ?_⟩
  intro l hl hNot hTouch
  have hAssociated : l ∈ associated := mem_filter.mpr ⟨hl, hTouch⟩
  have hOmitted : l ∈ omitted := by
    by_contra h
    exact hNot (mem_sdiff.mpr ⟨hAssociated, h⟩)
  obtain ⟨a, ha, hla⟩ := mem_biUnion.mp hOmitted
  exact (mem_filter.mp ((hReserved a ha).1 hla)).2

open Classical in
/-- Reserving four exclusive lows leaves three incidences at each mark. -/
theorem exists_marked_incidence_remainder {H M : Finset (Fin n)}
    (hM : M ⊆ H) (hOld : ∀ m ∈ M, bareContacts G (univ \ H) m = 7)
    (hExclusive : ∀ m ∈ M, 4 ≤
      (((univ \ H).filter (Bare G m)).filter (fun l => bareContacts G H l = 1)).card) :
    ∃ kept : Finset (Fin n), kept ⊆ univ \ H ∧ kept.card ≤ 3 * M.card ∧
      (∀ l ∈ kept, ∃ m ∈ M, Bare G m l) ∧
      (∀ m ∈ M, bareContacts G kept m = 3) ∧
      ∀ l ∈ univ \ H, l ∉ kept → (∃ m ∈ M, Bare G m l) → bareContacts G H l = 1 :=
  exists_marked_incidence_remainder_with_reserve 4 hM hOld hExclusive

end Erdos151.Order67
