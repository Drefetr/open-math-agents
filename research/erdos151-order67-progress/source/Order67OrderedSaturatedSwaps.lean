import Order67OrdinaryEnlargement

/-! The intermediate independent set records the order of saturated swaps. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- In two saturated enlargements, the first replacement pair survives
the second enlargement, while its second discarded anchor was still
present after the first. Thus the first pair misses that anchor. -/
theorem ordered_two_saturated_swaps
    {n : Nat} {G : SimpleGraph (Fin n)} {I J K H : Finset (Fin n)}
    (hFirst : OrdinaryEnlargementStep G I J)
    (hSecond : OrdinaryEnlargementStep G J K)
    (hMidInd : G.IsIndepSet J)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4) :
    ∃ a b : Fin n, ∃ P Q : Finset (Fin n),
      a ≠ b ∧ I \ K = {a,b} ∧
      P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧ K \ I = P ∪ Q ∧
      (∀ z ∈ P, G.Adj z a ∧ ¬ G.Adj z b) ∧
      (∀ z ∈ Q, G.Adj z b) := by
  let tail : OrdinaryEnlargementChain G J K 1 := .step hSecond (.refl K)
  let chain : OrdinaryEnlargementChain G I K 2 := .step hFirst tail
  have hKeep := (enlargement_chain_of_full_high_gain chain.toEnlargementChain (by omega)).1
  have hEmpty : (I ∩ H) \ K = ∅ := sdiff_eq_empty_iff_subset.mpr hKeep
  have hSat : (K ∩ H).card + ((I ∩ H) \ K).card =
      (I ∩ H).card + 2 * (1 + 1) := by simp [hEmpty, hGain]
  obtain ⟨hLostA, hPCard, hPersist, hPermanent, hTailSat⟩ :=
    enlargement_step_of_saturated_high_gain hFirst.size hFirst.lost tail.toEnlargementChain hSat
  obtain ⟨hLostB, hQCard, _, _, _⟩ :=
    enlargement_step_of_saturated_high_gain hSecond.size hSecond.lost
      (EnlargementChain.refl K) (by simpa using hTailSat)
  obtain ⟨a, haEq⟩ := card_eq_one.mp hLostA
  obtain ⟨b, hbEq⟩ := card_eq_one.mp hLostB
  have ha : a ∈ I \ J := by rw [haEq]; simp
  have hb : b ∈ J \ K := by rw [hbEq]; simp
  have haOld : a ∈ I \ K := hPermanent ha
  have haNotJ := (mem_sdiff.mp ha).2
  have hbJ := (mem_sdiff.mp hb).1
  have hab : a ≠ b := fun he => haNotJ (he ▸ hbJ)
  have hBInI : b ∈ I := by
    by_contra hNot
    have hbFirst : b ∈ J \ I := mem_sdiff.mpr ⟨hbJ, hNot⟩
    have hbK := (mem_sdiff.mp (mem_inter.mp (hPersist hbFirst)).1).1
    exact (mem_sdiff.mp hb).2 hbK
  have hLostEq : I \ K = {a,b} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxI, hxK⟩
      by_cases hxJ : x ∈ J
      · have hh : x ∈ J \ K := mem_sdiff.mpr ⟨hxJ, hxK⟩
        rw [hbEq, mem_singleton] at hh
        exact Or.inr hh
      · have hh : x ∈ I \ J := mem_sdiff.mpr ⟨hxI, hxJ⟩
        rw [haEq, mem_singleton] at hh
        exact Or.inl hh
    · rintro (rfl | rfl)
      · exact mem_sdiff.mp haOld
      · exact ⟨hBInI, (mem_sdiff.mp hb).2⟩
  have hQNew : K \ J ⊆ K \ I := by
    intro z hz
    obtain ⟨hzK, hzJ⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨hzK, ?_⟩
    intro hzI
    exact (mem_sdiff.mp (hPermanent (mem_sdiff.mpr ⟨hzI, hzJ⟩))).2 hzK
  have hNewEq : K \ I = (J \ I) ∪ (K \ J) := by
    ext z
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hzK, hzI⟩
      by_cases hzJ : z ∈ J
      · exact Or.inl ⟨hzJ, hzI⟩
      · exact Or.inr ⟨hzK, hzJ⟩
    · rintro (hz | hz)
      · have hh := (mem_inter.mp (hPersist (mem_sdiff.mpr hz))).1
        exact mem_sdiff.mp hh
      · exact mem_sdiff.mp (hQNew (mem_sdiff.mpr hz))
  have hDisj : Disjoint (J \ I) (K \ J) := disjoint_left.mpr (by
    intro z hzP hzQ
    exact (mem_sdiff.mp hzQ).2 (mem_sdiff.mp hzP).1)
  refine ⟨a, b, J \ I, K \ J, hab, hLostEq, hPCard, hQCard, hDisj, hNewEq, ?_, ?_⟩
  · intro z hz
    have hzJ := (mem_sdiff.mp hz).1
    have hne : z ≠ b := fun he => (mem_sdiff.mp hz).2 (he ▸ hBInI)
    exact ⟨hFirst.replacement_adj a ha z hz, fun h => hMidInd hzJ hbJ hne h⟩
  · intro z hz
    exact hSecond.replacement_adj b hb z hz

open Classical in
/-- If every candidate replacement pair meets every discarded anchor,
neither ordering of two saturated swaps can preserve independence. -/
theorem ordered_two_saturated_swaps_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} {I J K H : Finset (Fin n)}
    (hFirst : OrdinaryEnlargementStep G I J)
    (hSecond : OrdinaryEnlargementStep G J K)
    (hMidInd : G.IsIndepSet J)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hHit : ∀ P : Finset (Fin n), P ⊆ K \ I → P.card = 2 →
      ∀ b ∈ I \ K, ∃ z ∈ P, G.Adj z b) : False := by
  obtain ⟨a, b, P, Q, _, hLost, hPCard, _, _, hNew, hFirstPair, _⟩ :=
    ordered_two_saturated_swaps hFirst hSecond hMidInd hGain
  have hPSub : P ⊆ K \ I := by rw [hNew]; exact subset_union_left
  have hb : b ∈ I \ K := by rw [hLost]; simp
  obtain ⟨z, hz, hadj⟩ := hHit P hPSub hPCard b hb
  exact (hFirstPair z hz).2 hadj

open Classical in
/-- If the entrants form two two-element families, each swap must meet both
families whenever no discarded anchor meets the whole first family. If an
anchor meeting both families meets the whole second family, the first swap
cannot preserve independence. -/
theorem ordered_two_saturated_swaps_two_families_forbidden
    {n : Nat} {G : SimpleGraph (Fin n)} {I J K H A B : Finset (Fin n)}
    (hFirst : OrdinaryEnlargementStep G I J)
    (hSecond : OrdinaryEnlargementStep G J K)
    (hMidInd : G.IsIndepSet J)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hEntrants : K \ I = A ∪ B) (hACard : A.card = 2) (hBCard : B.card = 2)
    (hMiss : ∀ x ∈ I \ K, ∃ z ∈ A, ¬ G.Adj z x)
    (hCover : ∀ x ∈ I \ K,
      (∃ u ∈ A, G.Adj u x) → (∃ v ∈ B, G.Adj v x) → ∀ v ∈ B, G.Adj v x) : False := by
  obtain ⟨a, b, P, Q, _, hLost, hPCard, hQCard, hDisj, hNew, hP, hQ⟩ :=
    ordered_two_saturated_swaps hFirst hSecond hMidInd hGain
  have ha : a ∈ I \ K := by rw [hLost]; simp
  have hb : b ∈ I \ K := by rw [hLost]; simp
  have hUnion : P ∪ Q = A ∪ B := hNew.symm.trans hEntrants
  have hPA : ¬ P ⊆ A := by
    intro hSub
    have hEq : P = A := eq_of_subset_of_card_le hSub (by omega)
    obtain ⟨z, hz, hNot⟩ := hMiss a ha
    exact hNot (hP z (by simpa [hEq] using hz)).1
  have hQA : ¬ Q ⊆ A := by
    intro hSub
    have hEq : Q = A := eq_of_subset_of_card_le hSub (by omega)
    obtain ⟨z, hz, hNot⟩ := hMiss b hb
    exact hNot (hQ z (by simpa [hEq] using hz))
  have hFindB (S : Finset (Fin n)) (hSub : S ⊆ A ∪ B) (hNot : ¬ S ⊆ A) :
      ∃ z ∈ S, z ∈ B := by
    by_contra! hAvoid
    apply hNot
    intro z hz
    exact (mem_union.mp (hSub hz)).resolve_right (hAvoid z hz)
  have hPSub : P ⊆ A ∪ B := by rw [← hUnion]; exact subset_union_left
  have hQSub : Q ⊆ A ∪ B := by rw [← hUnion]; exact subset_union_right
  obtain ⟨v, hvP, hvB⟩ := hFindB P hPSub hPA
  obtain ⟨w, hwQ, hwB⟩ := hFindB Q hQSub hQA
  have hQNotB : ¬ Q ⊆ B := by
    intro hSub
    have hEq : Q = B := eq_of_subset_of_card_le hSub (by omega)
    exact disjoint_left.mp hDisj hvP (by simpa [hEq] using hvB)
  have hMeetA : ∃ u ∈ Q, u ∈ A := by
    by_contra! hAvoid
    apply hQNotB
    intro u hu
    exact (mem_union.mp (hQSub hu)).resolve_left (hAvoid u hu)
  obtain ⟨u, huQ, huA⟩ := hMeetA
  exact (hP v hvP).2 (hCover b hb ⟨u, huA, hQ u huQ⟩ ⟨w, hwB, hQ w hwQ⟩ v hvB)

end Erdos151.Order67
