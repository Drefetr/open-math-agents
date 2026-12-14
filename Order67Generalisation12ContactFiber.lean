import Order67Generalisation12ContactBijection

/-! Fiberwise identification for the `contactU` incidence bijection.

`contactLeftSet` projects onto the rooted pairs `(v,x)` with `x` an outsider, and
each fiber is the `contactU v x` set.  `contactRightSet` projects onto `y`, and
each fiber is the ordered distance-two set of the marked link at `y`.  Hence the
incidence identity follows from `card_contactLeftSet_eq_rightSet`. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Outsiders of a root, with the explicit adjacency condition. -/
noncomputable def outsiderSet (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x

/-- Ordered distance-two pairs of the marked link at `y`, explicitly. -/
noncomputable def distTwoOrdered (G : SimpleGraph (Fin n)) (y : Fin n) :
    Finset (Fin n × Fin n) :=
  univ.filter fun p =>
    G.Adj y p.1 ∧ ¬ Bare G y p.1 ∧ G.Adj y p.2 ∧ ¬ Bare G y p.2 ∧
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      ∃ z, G.Adj y z ∧ ¬ Bare G y z ∧ G.Adj p.1 z ∧ G.Adj p.2 z

/-- The `contactU` target set at `(v,x)`. -/
noncomputable def contactUTarget (G : SimpleGraph (Fin n)) (v x : Fin n) : Finset (Fin n) :=
  (commonNeighbours G v x).filter
    fun y => ∃ z ∈ commonNeighbours G v x, G.Adj y z

theorem contactU_eq_target_card (v x : Fin n) :
    contactU G v x = #(contactUTarget G v x) := rfl

/-- Each rooted fiber has cardinality `contactU v x`. -/
theorem fiber_contactLeftSet_card
    (v x : Fin n) (hx : x ∈ outsiderSet G v) :
    #((contactLeftSet G).filter (fun t => t.1 = v ∧ t.2.1 = x)) =
      contactU G v x := by
  classical
  rw [contactU_eq_target_card]
  refine Finset.card_bij (fun t _ => t.2.2) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨hleft, hv, hxeq⟩ := ht
    simp only [contactLeftSet, mem_filter, mem_univ, true_and] at hleft
    obtain ⟨_, _, hvy, hxy, z, hvz, hxz, hyz⟩ := hleft
    rw [hv] at hvy hvz
    rw [hxeq] at hxy hxz
    simp only [contactUTarget, mem_filter]
    exact ⟨by
      simp only [commonNeighbours, mem_filter, mem_univ, true_and]; exact ⟨hvy, hxy⟩,
      z, by
        simp only [commonNeighbours, mem_filter, mem_univ, true_and]; exact ⟨hvz, hxz⟩, hyz⟩
  · intro t1 ht1 t2 ht2 heq
    rw [mem_filter] at ht1 ht2
    obtain ⟨_, h1v, h1x⟩ := ht1
    obtain ⟨_, h2v, h2x⟩ := ht2
    obtain ⟨v1, x1, y1⟩ := t1
    obtain ⟨v2, x2, y2⟩ := t2
    simp only at h1v h1x h2v h2x heq
    subst h1v; subst h1x; subst h2v; subst h2x; subst heq
    rfl
  · intro y hy
    refine ⟨(v, x, y), ?_, rfl⟩
    simp only [contactUTarget, mem_filter, commonNeighbours, mem_filter, mem_univ, true_and] at hy
    obtain ⟨⟨hvy, hxy⟩, z, ⟨hvz, hxz⟩, hyz⟩ := hy
    rw [mem_filter]
    refine ⟨?_, rfl, rfl⟩
    simp only [contactLeftSet, mem_filter, mem_univ, true_and]
    simp only [outsiderSet, mem_filter, mem_univ, true_and] at hx
    exact ⟨hx.1, hx.2, hvy, hxy, z, hvz, hxz, hyz⟩

/-- The left triple set is the sum of the rooted contact counts. -/
theorem card_contactLeftSet_eq_sum :
    #(contactLeftSet G) = ∑ v, ∑ x ∈ outsiderSet G v, contactU G v x := by
  classical
  let P : Finset (Fin n × Fin n) :=
    univ.filter fun p => p.2 ∈ outsiderSet G p.1
  have hmaps : ∀ t ∈ contactLeftSet G, (t.1, t.2.1) ∈ P := by
    intro t ht
    simp only [contactLeftSet, mem_filter, mem_univ, true_and] at ht
    obtain ⟨hxv, hnx, _⟩ := ht
    simp only [P, mem_filter, mem_univ, true_and, outsiderSet, mem_filter, mem_univ, true_and]
    exact ⟨hxv, hnx⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.1)) (t := P)
    (by intro t ht; exact hmaps t ht)]
  have hfiber : ∀ p ∈ P, #((contactLeftSet G).filter (fun t => (t.1, t.2.1) = p)) =
      contactU G p.1 p.2 := by
    intro p hp
    obtain ⟨v, x⟩ := p
    simp only [P, mem_filter, mem_univ, true_and] at hp
    rw [show ((contactLeftSet G).filter (fun t : Fin n × Fin n × Fin n =>
        (t.1, t.2.1) = (v, x))) =
        ((contactLeftSet G).filter (fun t => t.1 = v ∧ t.2.1 = x)) by
      apply filter_congr
      intro t _
      simp only [Prod.mk.injEq]]
    exact fiber_contactLeftSet_card v x hp
  rw [Finset.sum_congr rfl hfiber]
  -- Convert the sum over `P` to the nested sum over outsiders.
  simp only [P]
  rw [Finset.sum_filter]
  rw [show (univ : Finset (Fin n × Fin n)) = (univ : Finset (Fin n)) ×ˢ univ by
    rw [Finset.univ_product_univ]]
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp

open Classical in
/-- The right triple set is the sum of the ordered distance-two counts. -/
theorem card_contactRightSet_eq_sum :
    #(contactRightSet G) = ∑ y, #(distTwoOrdered G y) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.1)
    (t := univ) (by intro t ht; exact mem_univ t.1)]
  apply sum_congr rfl
  intro y _
  refine Finset.card_bij (fun t _ => (t.2.1, t.2.2)) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨hright, hy⟩ := ht
    simp only [contactRightSet, mem_filter, mem_univ, true_and] at hright
    obtain ⟨hyv, hnvy, hyx, hnxy, hvx, hnx, z, hyz, hnzy, hvz, hxz⟩ := hright
    simp only [distTwoOrdered, mem_filter, mem_univ, true_and]
    exact ⟨by simpa [hy] using hyv, by simpa [hy] using hnvy,
      by simpa [hy] using hyx, by simpa [hy] using hnxy,
      hvx, hnx, z, by simpa [hy] using hyz, by simpa [hy] using hnzy, hvz, hxz⟩
  · intro t1 ht1 t2 ht2 heq
    rw [mem_filter] at ht1 ht2
    obtain ⟨_, h1y⟩ := ht1
    obtain ⟨_, h2y⟩ := ht2
    obtain ⟨y1, v1, x1⟩ := t1
    obtain ⟨y2, v2, x2⟩ := t2
    simp only at h1y h2y heq
    subst h1y; subst h2y
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  · intro p hp
    obtain ⟨v, x⟩ := p
    simp only [distTwoOrdered, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hyv, hnvy, hyx, hnxy, hvx, hnx, z, hyz, hnzy, hvz, hxz⟩ := hp
    refine ⟨(y, v, x), ?_, rfl⟩
    rw [mem_filter]
    refine ⟨?_, rfl⟩
    simp only [contactRightSet, mem_filter, mem_univ, true_and]
    exact ⟨hyv, hnvy, hyx, hnxy, hvx, hnx, z, hyz, hnzy, hvz, hxz⟩

/-- The incidence identity for `contactU`. -/
theorem contactU_incidence :
    (∑ v, ∑ x ∈ outsiderSet G v, contactU G v x) =
      ∑ y, #(distTwoOrdered G y) := by
  rw [← card_contactLeftSet_eq_sum (G := G),
    ← card_contactRightSet_eq_sum (G := G),
    card_contactLeftSet_eq_rightSet (G := G)]

#print axioms card_contactLeftSet_eq_sum
#print axioms card_contactRightSet_eq_sum
#print axioms contactU_incidence
end Erdos151.Order67.G12
