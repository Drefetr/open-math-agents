import Order67BarePacking
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! The graph meaning of the complete terminal flags in the matching census. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Old lows with no bare contact to the proposed high support. -/
noncomputable def missedOldLows (old support : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact old.filter (fun x => ∀ y ∈ support, ¬ Bare G y x)

@[simp] theorem mem_missedOldLows {old support : Finset (Fin n)} {x : Fin n} :
    x ∈ missedOldLows G old support ↔ x ∈ old ∧ ∀ y ∈ support, ¬ Bare G y x := by
  classical
  simp [missedOldLows]

private theorem indep_of_bare_neighbors {old : Finset (Fin n)} {mark : Fin n}
    (hOld : ∀ x ∈ old, Bare G mark x) : G.IsIndepSet (old : Set (Fin n)) := by
  intro a ha b hb _ hab
  exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩

private theorem indep_union_iff_missed {old support retained : Finset (Fin n)}
    (hOld : G.IsIndepSet (old : Set (Fin n)))
    (hSupport : G.IsIndepSet (support : Set (Fin n))) (hDisjoint : Disjoint support old)
    (hPure : ∀ y ∈ support, ∀ x, G.Adj y x → Bare G y x) (hRetained : retained ⊆ old) :
    G.IsIndepSet ((support ∪ retained : Finset (Fin n)) : Set (Fin n)) ↔
      retained ⊆ missedOldLows G old support := by
  constructor
  · intro hIndep x hx
    refine (mem_missedOldLows G).2 ⟨hRetained hx, ?_⟩
    intro y hy hBare
    have hNe : y ≠ x := fun he => (disjoint_left.mp hDisjoint hy) (he.symm ▸ hRetained hx)
    exact hIndep (mem_union.mpr (Or.inl hy)) (mem_union.mpr (Or.inr hx)) hNe hBare.1
  · intro hMiss a ha b hb hNe
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hSupport ha hb hNe
    · exact fun hab => ((mem_missedOldLows G).1 (hMiss hb)).2 a ha (hPure a ha b hab)
    · exact fun hab => ((mem_missedOldLows G).1 (hMiss ha)).2 b hb (hPure b hb a hab.symm)
    · exact hOld (hRetained ha) (hRetained hb) hNe

/-- In the ordinary independence-twelve branch, a fixed independent support
of seven pure highs can be joined to five old bare neighbors exactly when it
misses five of them. The bound also rules out a support missing six. -/
theorem complete_terminal_flag {old support : Finset (Fin n)} {mark : Fin n}
    (hOld : ∀ x ∈ old, Bare G mark x)
    (hSupport : G.IsIndepSet (support : Set (Fin n))) (hSupportCard : support.card = 7)
    (hDisjoint : Disjoint support old)
    (hPure : ∀ y ∈ support, ∀ x, G.Adj y x → Bare G y x)
    (hMax : ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ 12) :
    (missedOldLows G old support).card ≤ 5 ∧
      ((missedOldLows G old support).card = 5 ↔
        ∃ retained ⊆ old, retained.card = 5 ∧
          G.IsIndepSet ((support ∪ retained : Finset (Fin n)) : Set (Fin n))) := by
  classical
  let missed := missedOldLows G old support
  have hMissed : missed ⊆ old := fun _ hx => ((mem_missedOldLows G).1 hx).1
  have hIndepOld := indep_of_bare_neighbors G hOld
  have hIndep : G.IsIndepSet ((support ∪ missed : Finset (Fin n)) : Set (Fin n)) :=
    (indep_union_iff_missed G hIndepOld hSupport hDisjoint hPure hMissed).2 Subset.rfl
  have hDisjointMissed := hDisjoint.mono_right hMissed
  have hBound := hMax (support ∪ missed) hIndep
  rw [card_union_of_disjoint hDisjointMissed, hSupportCard] at hBound
  have hLe : missed.card ≤ 5 := by omega
  refine ⟨hLe, ?_⟩
  constructor
  · intro hSize
    exact ⟨missed, hMissed, hSize, hIndep⟩
  · rintro ⟨retained, hOldSubset, hFive, hIndepRetained⟩
    have hSubset :=
      (indep_union_iff_missed G hIndepOld hSupport hDisjoint hPure hOldSubset).1 hIndepRetained
    have hLower := card_le_card hSubset
    change retained.card ≤ missed.card at hLower
    change missed.card = 5
    omega

/-- The six entrants each have one bare witness among the old lows. Each of
the three discarded lows accounts for two entrants, since it cannot see the
mark's bare mate. -/
theorem exact_discarded_low_witnesses {old support : Finset (Fin n)} {mark mate : Fin n}
    (hOld : ∀ l ∈ old, Bare G mark l) (hMate : Bare G mark mate)
    (hMateMem : mate ∈ support) (hOldCard : old.card = 8) (hSupportCard : support.card = 7)
    (hMissedCard : (missedOldLows G old support).card = 5)
    (hCoverage : ∀ x ∈ support.erase mate, ∃ l ∈ old, Bare G x l)
    (hCap : ∀ l ∈ old \ missedOldLows G old support, bareContacts G support l ≤ 2) :
    (∀ x ∈ support.erase mate, bareContacts G old x = 1) ∧
      (∀ l ∈ old \ missedOldLows G old support, bareContacts G (support.erase mate) l = 2) := by
  classical
  let missed := missedOldLows G old support
  let discarded := old \ missed
  let entrants := support.erase mate
  have hMissed : missed ⊆ old := fun _ hl => ((mem_missedOldLows G).1 hl).1
  have hDiscardedCard : discarded.card = 3 := by
    rw [card_sdiff_of_subset hMissed, hOldCard, hMissedCard]
  have hEntrantsCard : entrants.card = 6 := by
    rw [card_erase_of_mem hMateMem, hSupportCard]
  have hMateMisses (l : Fin n) (hl : l ∈ old) : ¬ Bare G l mate := by
    intro hBare
    exact hMate.2 ⟨l, (hOld l hl).1.symm, hBare.1⟩
  have hOldContacts (x : Fin n) (hx : x ∈ entrants) :
      bareContacts G old x = bareContacts G discarded x := by
    unfold bareContacts
    congr 1
    ext l
    simp only [discarded, mem_filter, mem_sdiff]
    refine ⟨fun ⟨hl, hBare⟩ => ⟨⟨hl, ?_⟩, hBare⟩,
      fun ⟨⟨hl, _⟩, hBare⟩ => ⟨hl, hBare⟩⟩
    exact fun hMiss => ((mem_missedOldLows G).1 hMiss).2 x (mem_of_mem_erase hx) hBare
  have hEntrantCap (l : Fin n) (hl : l ∈ discarded) :
      bareContacts G entrants l ≤ 2 := by
    have hSame : bareContacts G entrants l = bareContacts G support l := by
      unfold bareContacts
      congr 1
      ext x
      simp only [entrants, mem_filter, mem_erase]
      refine ⟨fun ⟨⟨_, hx⟩, hBare⟩ => ⟨hx, hBare⟩, fun ⟨hx, hBare⟩ => ⟨⟨?_, hx⟩, hBare⟩⟩
      exact fun hEq => hMateMisses l (mem_sdiff.mp hl).1 (hEq ▸ hBare)
    rw [hSame]
    exact hCap l hl
  have hOne (x : Fin n) (hx : x ∈ entrants) : 1 ≤ bareContacts G discarded x := by
    rw [← hOldContacts x hx]
    obtain ⟨l, hl, hBare⟩ := hCoverage x hx
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hBare⟩⟩
  have hLower : entrants.card ≤ ∑ x ∈ entrants, bareContacts G discarded x := by
    simpa only [sum_const, smul_eq_mul, mul_one] using sum_le_sum hOne
  have hUpper := sum_bareContacts_le_twice_card hEntrantCap
  have hExact : (∑ x ∈ entrants, bareContacts G discarded x) = 6 := by omega
  have hExact' : (∑ l ∈ discarded, bareContacts G entrants l) = 6 :=
    (sum_bareContacts_comm entrants discarded).symm.trans hExact
  constructor
  · intro x hx
    rw [hOldContacts x hx]
    by_contra hNot
    have hStrict : 1 < bareContacts G discarded x := by
      have := hOne x hx
      omega
    have hSum := sum_lt_sum hOne ⟨x, hx, hStrict⟩
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    omega
  · intro l hl
    change bareContacts G entrants l = 2
    by_contra hNot
    have hStrict : bareContacts G entrants l < 2 := by
      have := hEntrantCap l hl
      omega
    have hSum := sum_lt_sum hEntrantCap ⟨l, hl, hStrict⟩
    simp only [sum_const, smul_eq_mul] at hSum
    omega

/-- A discarded low is outside the terminal and is different from its mark.
When the mark accounts for all excess, the low has at most two support contacts. -/
theorem discarded_low_contacts_le_two_of_concentrated_excess
    {old support terminal : Finset (Fin n)} {mark : Fin n}
    (hOld : ∀ l ∈ old, Bare G mark l) (hDisjoint : Disjoint support old)
    (hTerminal : terminal = support ∪ missedOldLows G old support) (hMark : mark ∉ terminal)
    (hExcess : (∑ y ∈ univ \ terminal, (bareContacts G terminal y - 2)) =
      bareContacts G terminal mark - 2)
    {l : Fin n} (hl : l ∈ old \ missedOldLows G old support) : bareContacts G support l ≤ 2 := by
  classical
  obtain ⟨hlOld, hlMissed⟩ := mem_sdiff.mp hl
  have hlOut : l ∉ terminal := by
    rw [hTerminal, mem_union]
    exact fun h => h.elim (fun hSupport => disjoint_left.mp hDisjoint hSupport hlOld) hlMissed
  have hlNe : l ≠ mark := fun h => G.irrefl (h ▸ (hOld l hlOld).1)
  have hCap := bareContacts_le_two_of_concentrated_excess hMark hlOut hlNe hExcess
  have hSub : support ⊆ terminal := by
    rw [hTerminal]
    exact subset_union_left
  exact (card_le_card (filter_subset_filter _ hSub)).trans hCap

/-- Label the selected side of a bare matching by the seven indices and its
mates by the opposite Boolean. A distinguished pair can go first. -/
theorem label_matching_from_support {U : Type*} [Fintype U] (selected : Finset U)
    (hSize : selected.card = 7) (hOrder : Fintype.card U = 14)
    (mate : U → U) (hInvolutive : Function.Involutive mate)
    (hOpposite : ∀ x ∈ selected, mate x ∉ selected) {mark : U} (hMate : mate mark ∈ selected) :
    ∃ e : Fin 7 × Bool ≃ U,
      e (0, false) = mate mark ∧ e (0, true) = mark ∧
      ∀ i, e (i, false) ∈ selected ∧ mate (e (i, false)) = e (i, true) := by
  classical
  let order := selected.equivFinOfCardEq hSize
  let first := order ⟨mate mark, hMate⟩
  let representative := (Equiv.swap (0 : Fin 7) first).trans order.symm
  have hFirst : representative 0 = ⟨mate mark, hMate⟩ := by
    simp [representative, first, Equiv.swap_apply_left]
  let label (pair : Fin 7 × Bool) : U :=
    if pair.2 then mate (representative pair.1) else representative pair.1
  have hInjective : Function.Injective label := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c
    · exact Prod.ext (representative.injective (Subtype.ext (by simpa [label] using h))) rfl
    · have he : (representative i : U) = mate (representative j) := by simpa [label] using h
      exact (hOpposite _ (representative j).2 (he ▸ (representative i).2)).elim
    · have he : (representative j : U) = mate (representative i) := by simpa [label] using h.symm
      exact (hOpposite _ (representative i).2 (he ▸ (representative j).2)).elim
    · exact Prod.ext (representative.injective (Subtype.ext
        (hInvolutive.injective (by simpa [label] using h)))) rfl
  have hBijective := (Fintype.bijective_iff_injective_and_card label).2
    ⟨hInjective, by simp [hOrder]⟩
  refine ⟨Equiv.ofBijective label hBijective, ?_, ?_, ?_⟩
  · change (representative 0 : U) = mate mark
    rw [hFirst]
  · change mate (representative 0) = mark
    rw [hFirst]
    exact hInvolutive mark
  · intro i
    exact ⟨(representative i).2, rfl⟩

end Erdos151.Order67
