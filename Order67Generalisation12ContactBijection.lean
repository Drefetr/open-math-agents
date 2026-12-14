import Order67Generalisation12ContactIncidence

/-! The `contactU` incidence bijection.

The rooted contact triples `(v,x,y)` and the per-link triples `(y,v,x)` are in
bijection by the cyclic swap `(v,x,y) ↦ (y,v,x)`.  The witness `z` makes the
required non-bare conditions automatic. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Rooted contact triples `(v,x,y)`: `x` is an outsider for `v`, `y` is a
common neighbour, and some common neighbour `z` is adjacent to `y`. -/
noncomputable def contactLeftSet (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter fun t =>
    t.2.1 ≠ t.1 ∧ ¬ G.Adj t.1 t.2.1 ∧
      G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 ∧
      ∃ z, G.Adj t.1 z ∧ G.Adj t.2.1 z ∧ G.Adj t.2.2 z

/-- Per-link triples `(y,v,x)`: `v,x` are marked neighbours of `y` at distance
two in the marked link. -/
noncomputable def contactRightSet (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter fun t =>
    G.Adj t.1 t.2.1 ∧ ¬ Bare G t.1 t.2.1 ∧
      G.Adj t.1 t.2.2 ∧ ¬ Bare G t.1 t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧
      ∃ z, G.Adj t.1 z ∧ ¬ Bare G t.1 z ∧ G.Adj t.2.1 z ∧ G.Adj t.2.2 z

/-- The cyclic swap. -/
def swapTriple (t : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n :=
  (t.2.2, t.1, t.2.1)

/-- Its inverse. -/
def unswapTriple (t : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n :=
  (t.2.1, t.2.2, t.1)

theorem unswap_swap (t : Fin n × Fin n × Fin n) :
    unswapTriple (swapTriple t) = t := by
  obtain ⟨v, x, y⟩ := t
  rfl

theorem swap_unswap (t : Fin n × Fin n × Fin n) :
    swapTriple (unswapTriple t) = t := by
  obtain ⟨y, v, x⟩ := t
  rfl

/-- Membership equivalence under the cyclic swap. -/
theorem contactLeftSet_swap_iff [DecidableRel G.Adj] (t : Fin n × Fin n × Fin n) :
    t ∈ contactLeftSet G ↔ swapTriple t ∈ contactRightSet G := by
  classical
  obtain ⟨v, x, y⟩ := t
  constructor
  · intro ht
    simp only [contactLeftSet, mem_filter, mem_univ, true_and] at ht
    obtain ⟨hxv, hnx, hvy, hxy, z, hvz, hxz, hyz⟩ := ht
    simp only [contactRightSet, swapTriple, mem_filter, mem_univ, true_and]
    refine ⟨hvy.symm, not_bare_of_common (y := y) (v := v) (z := z) hyz hvz.symm,
      hxy.symm, not_bare_of_common (y := y) (v := x) (z := z) hyz hxz.symm,
      Ne.symm hxv, hnx, z, hyz,
      not_bare_of_common (y := y) (v := z) (z := v) hvy.symm hvz, hvz, hxz⟩
  · intro ht
    simp only [contactRightSet, swapTriple, mem_filter, mem_univ, true_and] at ht
    obtain ⟨hyv, hnvy, hyx, hnxy, hvx, hnx, z, hyz, hnzy, hvz, hxz⟩ := ht
    simp only [contactLeftSet, mem_filter, mem_univ, true_and]
    exact ⟨Ne.symm hvx, hnx, hyv.symm, hyx.symm, z, hvz, hxz, hyz⟩

/-- The two triple sets have the same cardinality. -/
theorem card_contactLeftSet_eq_rightSet [DecidableRel G.Adj] :
    #(contactLeftSet G) = #(contactRightSet G) := by
  classical
  refine Finset.card_bij' (fun t _ => swapTriple t) (fun t _ => unswapTriple t) ?_ ?_ ?_ ?_
  · intro t ht
    exact (contactLeftSet_swap_iff (G := G) t).mp ht
  · intro t ht
    have hmem : swapTriple (unswapTriple t) ∈ contactRightSet G := by
      rw [swap_unswap]; exact ht
    exact (contactLeftSet_swap_iff (G := G) (unswapTriple t)).mpr hmem
  · intro t _
    exact unswap_swap t
  · intro t _
    exact swap_unswap t

#print axioms contactLeftSet_swap_iff
#print axioms card_contactLeftSet_eq_rightSet
end Erdos151.Order67.G12
