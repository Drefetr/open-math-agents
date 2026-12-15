import Order67Generalisation12OriginalLabels

/-! Transfer finite exclusions to arbitrary labelled children by restricting both
graphs along the same embedding, then pruning the unwitnessed marked edges. -/

namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {n : Nat}

def restrictFin (L : LabelledGraph V) (e : Fin n ↪ V) : LabelledGraph (Fin n) where
  graph := L.graph.comap e
  forbidden := L.forbidden.comap e
  forbidden_subgraph := by
    intro x y h
    exact L.forbidden_subgraph (x := e x) (y := e y) h
  forbidden_no_triangle := by
    intro x y h z hz
    exact L.forbidden_no_triangle (x := e x) (y := e y) h (e z) hz

theorem safe_restrictFin_map (L : LabelledGraph V) (e : Fin n ↪ V) (T : Finset (Fin n))
    (h : Safe (restrictFin L e) T) : Safe L (T.map e) := by
  constructor
  · intro a ha b hb c hc
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
    exact h.1 a' ha' b' hb' c' hc'
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    exact h.2 a' ha' b' hb'

theorem bareDegree_pruned_restrictFin_le (L : LabelledGraph V) [DecidableRel L.forbidden.Adj]
    (e : Fin n ↪ V) (v : Fin n) :
    bareDegree (pruneUnwitnessed (restrictFin L e)).graph v ≤ L.forbidden.degree (e v) := by
  let B := univ.filter (Bare (pruneUnwitnessed (restrictFin L e)).graph v)
  have hsub : B.map e ⊆ L.forbidden.neighborFinset (e v) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    apply (L.forbidden.mem_neighborFinset _ _).mpr
    exact (pruned_forbidden_iff_bare (restrictFin L e) v x).mpr (mem_filter.mp hx).2
  have hcard := card_le_card hsub
  rw [card_map, L.forbidden.card_neighborFinset_eq_degree] at hcard
  exact hcard

/-- Exclusion at a single order bounds the entire inherited family. -/
theorem labelled_card_lt_of_original_exclusion {s H D : Nat}
    (exclude : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      (∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) →
      Erdos151.Order67.highCount G ≤ H → (∀ v, bareDegree G v ≤ D) → False)
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj]
    (h4 : L.graph.CliqueFree 4) (cap : ∀ T, Safe L T → T.card ≤ s)
    (hH : highCount L ≤ H) (hD : ∀ v, L.forbidden.degree v ≤ D) :
    Fintype.card V < n := by
  by_contra! hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using hle)
  let R := restrictFin L e
  let G := (pruneUnwitnessed R).graph
  have hd (v : Fin n) : bareDegree G v ≤ L.forbidden.degree (e v) :=
    bareDegree_pruned_restrictFin_le L e v
  apply exclude G
  · apply h4.comap
    apply SimpleGraph.isContained_iff_exists_le_comap.mpr
    refine ⟨e, ?_⟩
    rintro x y (hf | ⟨h,_⟩)
    · exact R.forbidden_subgraph hf
    · exact h
  · intro T h
    have hmap := safe_restrictFin_map L e T ((pruned_ordinary_safe_iff R T).mp h)
    simpa using cap _ hmap
  · let B := univ.filter fun v => 6 ≤ bareDegree G v
    have hsub : B.map e ⊆ highVertices L := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hv).2 (hd v)⟩
    have hcard := card_le_card hsub
    rw [card_map] at hcard
    exact le_trans hcard hH
  · exact fun v => (hd v).trans (hD (e v))

theorem ceiling59_of_original60
    (exclude : ∀ G : SimpleGraph (Fin 60), G.CliqueFree 4 →
      (∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12) →
      Erdos151.Order67.highCount G ≤ 13 → (∀ v, bareDegree G v ≤ 10) → False)
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    (h4 : L.graph.CliqueFree 4) (cap : ∀ T, Safe L T → T.card ≤ 12)
    (hH : highCount L ≤ 13) (hD : ∀ v, L.forbidden.degree v ≤ 10) :
    Fintype.card V ≤ 59 := by
  have h := labelled_card_lt_of_original_exclusion exclude L h4 cap hH hD
  omega

#print axioms labelled_card_lt_of_original_exclusion
#print axioms ceiling59_of_original60

end Erdos151.Order67.Generalisation12.Luna
