import Order67BarePacking

/-! If four of the five omitted highs have used both contacts on the six selected highs,
the fifth can meet only the two selected highs outside the grade-nine set. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem two_mark_last_omitted_degree_le_two {G : SimpleGraph (Fin 67)}
    {H S A B R : Finset (Fin 67)} (hH : H.card=13) (hS : S.card=8) (hSH : S ⊆ H)
    (hAS : A ⊆ S) (hA : A.card=6) (hBA : B ⊆ A) (hB : 4 ≤ B.card)
    (hRO : R ⊆ H \ S) (hR : 4 ≤ R.card)
    (hRdeg : ∀ t ∈ R, bareContacts G H t ≤ 2 ∧ 2 ≤ bareContacts G A t)
    (hMark : ∀ t ∈ S \ A, ∀ z ∈ H, ¬ Bare G z t)
    (hNext : ∀ t ∈ B, ∀ z ∈ H, Bare G z t → bareContacts G H z ≤ 2) :
    ∀ z ∈ H \ S, bareContacts G H z ≤ 2 := by
  let O := H \ S
  have hO : O.card=5 := by change (H \ S).card=5; rw [card_sdiff_of_subset hSH,hH,hS]
  have hRonly (t : Fin 67) (ht : t ∈ R) : H.filter (Bare G t) = A.filter (Bare G t) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (filter_subset_filter _ (hAS.trans hSH))
    exact (hRdeg t ht).1.trans (hRdeg t ht).2
  intro z hz
  by_contra! hBad
  have hzH := (mem_sdiff.mp hz).1
  have hzR : z ∉ R := fun ht => (by omega : ¬ bareContacts G H z ≤ 2) (hRdeg z ht).1
  have hOeq : insert z R=O := by
    apply eq_of_subset_of_card_le (insert_subset hz hRO)
    rw [card_insert_of_notMem hzR,hO]
    omega
  have hSub : H.filter (Bare G z) ⊆ A \ B := by
    intro t ht
    obtain ⟨htH,hb⟩ := mem_filter.mp ht
    have htS : t ∈ S := by
      by_contra htS
      have htO : t ∈ insert z R := hOeq ▸ (mem_sdiff.mpr ⟨htH,htS⟩ : t ∈ O)
      rcases mem_insert.mp htO with rfl | htR
      · exact hb.1.ne rfl
      · have hRev : Bare G t z := ⟨hb.1.symm,fun ⟨v,h₁,h₂⟩ => hb.2 ⟨v,h₂,h₁⟩⟩
        have hzAdj : z ∈ H.filter (Bare G t) := mem_filter.mpr ⟨hzH,hRev⟩
        rw [hRonly t htR] at hzAdj
        exact (mem_sdiff.mp hz).2 (hAS (mem_filter.mp hzAdj).1)
    have hta : t ∈ A := by
      by_contra htA
      exact hMark t (mem_sdiff.mpr ⟨htS,htA⟩) z hzH hb
    exact mem_sdiff.mpr ⟨hta,fun htB => (by omega : ¬ bareContacts G H z ≤ 2) (hNext t htB z hzH hb)⟩
  have hc := card_le_card hSub
  rw [card_sdiff_of_subset hBA,hA] at hc
  change bareContacts G H z ≤ 6-B.card at hc
  omega

#print axioms two_mark_last_omitted_degree_le_two
end Erdos151.Order67.AfterIsolation
