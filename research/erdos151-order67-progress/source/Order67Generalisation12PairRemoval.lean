import Order67Generalisation12EIdentity

/-! The high-root ordered-pair count for the G12 pair-removal correction.

Let `H` be the high set.  The ordered distinct high pairs number `H(H-1)`.  The
bare-adjacent ordered high pairs number `∑_y t_y` over high `y`, where `t_y` is
the number of high bare neighbours.  The ordered nonadjacent high pairs are a
subset of the complement of the bare-adjacent pairs, hence

`#(nonadjacent ordered high pairs) ≤ H(H-1) - ∑_{y high} t_y`.

This is the correction term `∑ t_y(t_y-1)` in the G12 `C` inequality. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Ordered distinct high pairs. -/
noncomputable def highPairs (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (highSet G).offDiag

/-- Ordered high pairs joined by a bare edge. -/
noncomputable def bareHighPairs (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (highPairs G).filter fun p => Bare G p.1 p.2

/-- Ordered nonadjacent high pairs. -/
noncomputable def nonadjHighPairs (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (highPairs G).filter fun p => ¬ G.Adj p.1 p.2

theorem card_highPairs :
    #(highPairs G) = (highSet G).card * (highSet G).card - (highSet G).card := by
  unfold highPairs
  rw [Finset.offDiag_card]

theorem bareHighPairs_subset : bareHighPairs G ⊆ highPairs G := by
  classical
  unfold bareHighPairs
  exact filter_subset _ _

theorem nonadjHighPairs_subset_sdiff :
    nonadjHighPairs G ⊆ highPairs G \ bareHighPairs G := by
  classical
  intro p hp
  unfold nonadjHighPairs at hp
  rw [mem_filter] at hp
  obtain ⟨hpair, hnon⟩ := hp
  rw [mem_sdiff]
  refine ⟨hpair, ?_⟩
  intro hbare
  unfold bareHighPairs at hbare
  rw [mem_filter] at hbare
  exact hnon hbare.2.1

/-- The bare-adjacent ordered high pairs are counted by the high bare contacts. -/
theorem card_bareHighPairs :
    #(bareHighPairs G) =
      ∑ y : Fin n, if 6 ≤ bareDegree G y then highBareContacts G y else 0 := by
  classical
  have hfiber (y : Fin n) (hy : y ∈ highSet G) :
      (bareHighPairs G).filter (fun p : Fin n × Fin n => p.1 = y) =
        ((highSet G).filter (Bare G y)).image (fun z => (y, z)) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [bareHighPairs, highPairs, mem_filter, Finset.mem_offDiag,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hne⟩, hbare⟩, hay⟩
      refine ⟨b, ⟨hb, ?_⟩, hay.symm, rfl⟩
      simpa [hay] using hbare
    · rintro ⟨z, ⟨hz, hbare⟩, rfl, rfl⟩
      exact ⟨⟨⟨hy, hz, hbare.1.ne⟩, hbare⟩, rfl⟩
  have hmaps : ∀ p ∈ bareHighPairs G, p.1 ∈ highSet G := by
    intro p hp
    unfold bareHighPairs highPairs at hp
    rw [mem_filter, Finset.mem_offDiag] at hp
    exact hp.1.1
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := bareHighPairs G)
    (t := highSet G) (by
      intro p hp
      exact hmaps p hp)]
  rw [← Finset.sum_filter]
  apply sum_congr rfl
  intro y hy
  rw [hfiber y hy]
  rw [Finset.card_image_of_injective _ (by intro a b hab; simpa using hab)]
  unfold highBareContacts
  rfl

/-- The pair-removal correction bound. -/
theorem card_nonadjHighPairs_le :
    #(nonadjHighPairs G) ≤
      (highSet G).card * (highSet G).card - (highSet G).card -
        ∑ y : Fin n, if 6 ≤ bareDegree G y then highBareContacts G y else 0 := by
  classical
  have hle := card_le_card (nonadjHighPairs_subset_sdiff (G := G))
  rw [Finset.card_sdiff] at hle
  rw [Finset.inter_eq_left.mpr (bareHighPairs_subset (G := G)),
    card_highPairs, card_bareHighPairs] at hle
  exact hle

#print axioms card_bareHighPairs
#print axioms card_nonadjHighPairs_le
end Erdos151.Order67.G12
