import Order67OrdinaryEnlargement

/-! Pairing high entrants with permanently discarded anchors. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- In a chain that saturates the high-gain bound, every permanently
discarded original anchor has two replacement vertices, and these pairs
partition the final new vertices. The equality charges each lost old high
against the net increase, so the result also covers high replacements. -/
theorem ordinary_saturated_high_gain_pairing {I K H : Finset (Fin n)} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hSat : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m) :
    ∃ pair : Fin n → Finset (Fin n),
      (∀ l ∈ I \ K, (pair l).card = 2 ∧ pair l ⊆ K \ I ∧
        ∀ z ∈ pair l, G.Adj z l) ∧
      ∀ z ∈ K \ I, ∃! l : Fin n, l ∈ I \ K ∧ z ∈ pair l := by
  induction hChain with
  | refl I =>
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro l hl
      simp at hl
    · intro z hz
      simp at hz
  | @step I J K m hStep hRest ih =>
    obtain ⟨hLost, hAdded, hFinal, hPermanent, hTailGain⟩ :=
      enlargement_step_of_saturated_high_gain hStep.size hStep.lost
        hRest.toEnlargementChain hSat
    obtain ⟨l, hSingleton⟩ := card_eq_one.mp hLost
    have hl : l ∈ I \ J := by simp [hSingleton]
    have hlOld : l ∈ I \ K := hPermanent hl
    have hlNotJ : l ∉ J := (mem_sdiff.mp hl).2
    have hTailLost : J \ K ⊆ I \ K := by
      intro a ha
      obtain ⟨haJ, haK⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨?_, haK⟩
      by_contra haI
      have hh := hFinal (mem_sdiff.mpr ⟨haJ, haI⟩)
      exact haK (mem_sdiff.mp (mem_inter.mp hh).1).1
    have hTailNew : K \ J ⊆ K \ I := by
      intro z hz
      obtain ⟨hzK, hzJ⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨hzK, ?_⟩
      intro hzI
      exact (mem_sdiff.mp (hPermanent (mem_sdiff.mpr ⟨hzI, hzJ⟩))).2 hzK
    have hPartition : ∀ a ∈ I \ K, a = l ∨ a ∈ J \ K := by
      intro a ha
      obtain ⟨haI, haK⟩ := mem_sdiff.mp ha
      by_cases haJ : a ∈ J
      · exact Or.inr (mem_sdiff.mpr ⟨haJ, haK⟩)
      · have hh : a ∈ I \ J := mem_sdiff.mpr ⟨haI, haJ⟩
        rw [hSingleton, mem_singleton] at hh
        exact Or.inl hh
    obtain ⟨tail, hTailPairs, hTailUnique⟩ := ih hTailGain
    let pair := fun a => if a = l then J \ I else tail a
    have hFirstSub : J \ I ⊆ K \ I := by
      intro z hz
      exact (mem_inter.mp (hFinal hz)).1
    have hPairTail (a : Fin n) (ha : a ∈ J \ K) : pair a = tail a := by
      have hne : a ≠ l := fun h => hlNotJ (h ▸ (mem_sdiff.mp ha).1)
      simp [pair, hne]
    refine ⟨pair, ?_, ?_⟩
    · intro a ha
      rcases hPartition a ha with rfl | haTail
      · simp only [pair, if_pos rfl]
        exact ⟨hAdded, hFirstSub, fun z hz => hStep.replacement_adj _ hl z hz⟩
      · rw [hPairTail a haTail]
        obtain ⟨hCard, hSub, hAdj⟩ := hTailPairs a haTail
        exact ⟨hCard, Subset.trans hSub hTailNew, hAdj⟩
    · intro z hz
      by_cases hzJ : z ∈ J
      · have hzFirst : z ∈ J \ I := mem_sdiff.mpr ⟨hzJ, (mem_sdiff.mp hz).2⟩
        refine ⟨l, ⟨hlOld, by simp [pair, hzFirst]⟩, ?_⟩
        intro a ha
        rcases hPartition a ha.1 with rfl | haTail
        · rfl
        · have hMem : z ∈ tail a := by simpa [hPairTail a haTail] using ha.2
          have hzNotJ := (mem_sdiff.mp ((hTailPairs a haTail).2.1 hMem)).2
          exact (hzNotJ hzJ).elim
      · have hzTail : z ∈ K \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, hzJ⟩
        obtain ⟨a, ha, hUnique⟩ := hTailUnique z hzTail
        have haOld := hTailLost ha.1
        refine ⟨a, ⟨haOld, by simpa [hPairTail a ha.1] using ha.2⟩, ?_⟩
        intro b hb
        rcases hPartition b hb.1 with rfl | hbTail
        · have hh : z ∈ J \ I := by simpa [pair] using hb.2
          exact (hzJ (mem_sdiff.mp hh).1).elim
        · have hh : z ∈ tail b := by simpa [hPairTail b hbTail] using hb.2
          exact hUnique b ⟨hbTail, hh⟩

/-- A saturated ordinary enlargement chain partitions all final new highs
into two-element groups, each adjacent to its distinct discarded original
anchor. This is the general form of the two- and three-swap pairings. -/
theorem ordinary_saturated_terminal_pairing {I K H : Finset (Fin n)} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card = (I ∩ H).card + 2 * m) :
    ∃ pair : Fin n → Finset (Fin n),
      (∀ l ∈ I \ K, (pair l).card = 2 ∧ pair l ⊆ K \ I ∧
        ∀ z ∈ pair l, G.Adj z l) ∧
      ∀ z ∈ K \ I, ∃! l : Fin n, l ∈ I \ K ∧ z ∈ pair l := by
  have hKeep := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
  have hEmpty : (I ∩ H) \ K = ∅ := sdiff_eq_empty_iff_subset.mpr hKeep
  apply ordinary_saturated_high_gain_pairing (H := H) hChain
  simpa only [hEmpty, card_empty, Nat.add_zero] using hGain

end Erdos151.Order67
