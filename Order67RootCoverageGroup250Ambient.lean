import Order67RootCoverageGroup250
import Order67SoleIsolateDegreeSixAmbient
import Order67ZeroMarkGlobalRank
import Order67ZeroMarkPRootRank

/-! Ambient graph witnesses and transport to the topology-250 representatives. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph Std.Sat
open scoped BigOperators

def degreeSixLabel (rows : Rows) (spokes : Vertex → Nat) : DegreeSixLabel where
  mask i := rootMaskCode (neighbors rows i)
  spokes := spokes

@[simp] theorem degreeSixLabel_neighbors (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel rows spokes).neighbors i = neighbors rows i := by
  ext j
  simp [DegreeSixLabel.neighbors, degreeSixLabel]

@[simp] theorem degreeSixLabel_grade (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel rows spokes).grade i = (neighbors rows i).card + spokes i := by
  rw [DegreeSixLabel.grade, degreeSixLabel_neighbors]
  rfl

private theorem mem_neighbors (rows : Rows) (i j : Vertex) :
    j ∈ neighbors rows i ↔ (graph rows).Adj i j := by simp [neighbors]

/-- The pointwise degree and spoke bounds used by the two terminal screens. -/
structure Bounds (rows : Rows) (spokes : Vertex → Nat) : Prop where
  degree : ∀ i, (neighbors rows i).card ≤ 5
  grade : ∀ i, (degreeSixLabel rows spokes).grade i ≤ 10
  zeroMark : ∀ i, spokes i ≤ 7
  noTD : ∀ i, (degreeSixLabel rows spokes).grade i = 10 → spokes i ≤ 5

private def oldEmbedding : Old ↪ Vertex where
  toFun i := (Fin.castAdd 8 i).castSucc
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Vertex => j.val) h)

private def outsideEmbedding : Outside ↪ Vertex where
  toFun i := (Fin.natAdd 5 i).castSucc
  inj' := fun _ _ h => by
    have he := congrArg Fin.val h
    apply Fin.ext
    change 5 + _ = 5 + _ at he
    omega

private def oldRange : Finset Vertex := univ.map oldEmbedding

private def outsideRange : Finset Vertex := univ.map outsideEmbedding

private theorem old_outside_partition :
    Disjoint oldRange outsideRange ∧ oldRange ∪ outsideRange = univ.erase 13 := by
  decide +kernel

private def isOld : RootMaskVertex Old Outside → Bool
  | some (.inl _) => true
  | _ => false

private theorem mem_oldRange (j : Vertex) : j ∈ oldRange ↔ isOld (rootMaskLabelEquiv 5 8 j) = true := by
  revert j
  decide +kernel

private theorem neighbors_root (rows : Rows) : neighbors rows 13 = oldRange := by
  ext j
  rw [mem_neighbors, mem_oldRange]
  change (rootMaskGraph outside rows).Adj (rootMaskLabelEquiv 5 8 (Fin.last 13))
    (rootMaskLabelEquiv 5 8 j) ↔ isOld (rootMaskLabelEquiv 5 8 j) = true
  rw [rootMaskLabelEquiv_root]
  rcases rootMaskLabelEquiv 5 8 j with _ | (_ | _) <;> simp [isOld] <;> first | rfl | trivial | exact id

private theorem neighbors_root_card (rows : Rows) : (neighbors rows 13).card = 5 := by
  simp [neighbors_root, oldRange]

private theorem outside_graph_adj (rows : Rows) (i j : Outside) :
    (graph rows).Adj (outsideEmbedding i) (outsideEmbedding j) ↔ outside.Adj i j := by
  change (rootMaskGraph outside rows).Adj
    (rootMaskLabelEquiv 5 8 (Fin.natAdd 5 i).castSucc)
    (rootMaskLabelEquiv 5 8 (Fin.natAdd 5 j).castSucc) ↔ outside.Adj i j
  simp only [rootMaskLabelEquiv_outside]
  rfl

private theorem old_outside_graph_adj (rows : Rows) (i : Old) (j : Outside) :
    (graph rows).Adj (oldEmbedding i) (outsideEmbedding j) ↔ j ∈ rows i :=
  rootMaskFinGraph_adj_old_outside outside rows i j

private theorem pullback_card {A : Type} [Fintype A] (f : A ↪ Vertex) (S : Finset Vertex) :
    (univ.filter fun i => f i ∈ S).card = (S ∩ univ.map f).card := by
  have heq : (univ.map f).filter (· ∈ S) = S ∩ univ.map f := by
    ext j
    simp [and_comm]
  rw [← heq, filter_map, card_map]
  rfl

private theorem oldCount_eq (S : Finset Vertex) : oldCount S = (S ∩ oldRange).card :=
  pullback_card oldEmbedding S

private theorem outsideCount_eq (S : Finset Vertex) : outsideCount S = (S ∩ outsideRange).card :=
  pullback_card outsideEmbedding S

private theorem support_partition (S : Finset Vertex) (hx : 13 ∉ S) :
    S.card = oldCount S + outsideCount S := by
  rw [oldCount_eq, outsideCount_eq, ← card_union_of_disjoint
    (old_outside_partition.1.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, old_outside_partition.2]
  congr 1
  ext j
  simp only [mem_inter, mem_erase, mem_univ, and_true]
  exact ⟨fun hj => ⟨hj, fun he => hx (he ▸ hj)⟩, And.left⟩

private theorem root_cost_eq (rows : Rows) (S : Finset Vertex) :
    cost rows true S = (∑ i ∈ S, (7 - zeroMarkDegreeFiveSpokeCap (neighbors rows i).card)) +
      ∑ j ∈ (univ \ S).erase 13, (2 - (S ∩ neighbors rows j).card) := by
  have hAllowed : (univ \ S).filter (fun i : Vertex => true = false ∨ i ≠ 13) = (univ \ S).erase 13 := by
    ext i
    simp [and_comm]
  simp only [cost, hAllowed, spokeDeficit, zeroMarkDegreeFiveSpokeCap]

/-- Translate the centered menu from total width to old and outside widths. -/
private theorem root_rank_index {p a b : Nat}
    (h : (p = 5 ∧ ((p + a = 5 ∧ b ≤ 10) ∨ ((p + a = 6 ∨ p + a = 7) ∧ b ≤ 5) ∨
      ((p + a = 8 ∨ p + a = 9) ∧ b ≤ 1))) ∨
      (p = 4 ∧ ((p + a = 6 ∧ b ≤ 4) ∨ (p + a = 8 ∧ b = 0)))) :
    ∃ r, p = (rootRanks r).1 ∧ a = (rootRanks r).2.1 ∧ b ≤ (rootRanks r).2.2 := by
  rcases h with ⟨hp, ⟨hw, hb⟩ | ⟨hw | hw, hb⟩ | ⟨hw | hw, hb⟩⟩ | ⟨hp, ⟨hw, hb⟩ | ⟨hw, hb⟩⟩
  · exact ⟨0, hp, by change a = 0; omega, hb⟩
  · exact ⟨2, hp, by change a = 1; omega, hb⟩
  · exact ⟨3, hp, by change a = 2; omega, hb⟩
  · exact ⟨5, hp, by change a = 3; omega, hb⟩
  · exact ⟨6, hp, by change a = 4; omega, hb⟩
  · exact ⟨1, hp, by change a = 2; omega, hb⟩
  · exact ⟨4, hp, by change a = 4; omega, Nat.le_of_eq hb⟩

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
variable {rows : Rows} {spokes : Vertex → Nat}

private theorem ambient_bare (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (i j : Vertex) :
    j ∈ neighbors rows i ↔ Bare G (e i) (e j) := by
  simpa only [degreeSixLabel_neighbors] using h.bare i j

private theorem ambient_independent_rows (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) :
    ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k := by
  intro i j hj k hk hjk
  have hEdge a ha : Bare G (e (oldEmbedding i)) (e (outsideEmbedding a)) :=
    (ambient_bare h _ _).mp ((mem_neighbors rows _ _).mpr ((old_outside_graph_adj rows i a).mpr ha))
  have hCross := (ambient_bare h _ _).mp ((mem_neighbors rows _ _).mpr ((outside_graph_adj rows j k).mpr hjk))
  exact (hEdge j hj).2 ⟨e (outsideEmbedding k), (hEdge k hk).1.symm, hCross.1.symm⟩

/-- An actual XII and a rooted bare ten give the two witnesses of the
compiled formula. A centered ordinary terminal is obtained from the
bare ten using the ambient independence and local-floor bounds. -/
theorem ambient_witnesses
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K) (hKSize : K.card = 12) :
    ∃ (T : Finset (Fin n)) (r : Fin 7),
      Witnesses rows (fun side => highLabels e (if side then T else K)) r := by
  classical
  let I := bareNeighborhood G (e 13)
  let cap := fun i => zeroMarkDegreeFiveSpokeCap (neighbors rows i).card
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e 13) z := by simp [I, bareNeighborhood]
  have hISize : I.card = 10 := (h.labelGrade 13).trans hRoot
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨T, m, hTInd, hTLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hIndI
  have hTSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hISize] at hTSize
  have hm : m ≤ 2 := by have := h.maxIndependent T hTInd; omega
  have hTFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ z ∈ univ \ T, min (bareContacts G T z) 2 := by
    obtain ⟨_, h10, h11, h12⟩ := h.floors T hTLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hMoves with rfl | rfl | rfl
    · simpa using h10 (by omega)
    · simpa using h11 (by omega)
    · simpa using h12 (by omega)
  have hSpoke (i : Vertex) : bareContacts G (univ \ univ.map e) (e i) = spokes i := h.spokes i
  have hCap (i : Vertex) : spokes i ≤ cap i := by
    apply zero_mark_degree_five_spokes_le_cap (bounds.degree i)
    · exact (degreeSixLabel_grade rows spokes i).symm ▸ bounds.grade i
    · exact bounds.zeroMark i
    · intro hi
      exact bounds.noTD i ((degreeSixLabel_grade rows spokes i).trans hi)
  obtain ⟨hOmit, hIndependent, hMenu⟩ := zero_mark_root_p_rank e (neighbors rows)
    (degreeSixLabel rows spokes).grade spokes cap (ambient_bare h) h.labelGrade hSpoke
    hISize (neighbors_root_card rows) hOld hTInd hChain h.lowDegree bounds.grade bounds.zeroMark bounds.noTD hCap hm hTFloor
  let S := highLabels e T
  have hP : (neighbors rows 13 ∩ S).card = oldCount S := by
    rw [neighbors_root, oldCount_eq, inter_comm]
  have hW := support_partition S hOmit
  rw [hP, hW, ← root_cost_eq rows S] at hMenu
  obtain ⟨r, hROld, hROutside, hRCost⟩ := root_rank_index hMenu
  have hGlobal := (zero_mark_global_rank e (neighbors rows) (ambient_bare h) hKInd hKSize
    h.lowDegree bounds.degree (fun i => (h.labelGrade i).le.trans (bounds.grade i))
    (fun i => (hSpoke i).le.trans (bounds.zeroMark i))
    (fun i hi => (hSpoke i).le.trans (bounds.noTD i ((h.labelGrade i).symm.trans hi)))
    ((h.floors K hKLocal).2.2.2 hKSize)).1
  refine ⟨T, r, ⟨bounds.degree, ambient_independent_rows h, hSorted, ?_, hGlobal.widthLower,
    hGlobal.widthUpper, ?_, hOmit, hROld, hROutside, hRCost⟩⟩
  · intro side i hi j hj
    cases side
    · exact fun hEdge => hGlobal.independent i hi j hj ((mem_neighbors rows i j).mpr hEdge)
    · exact fun hEdge => hIndependent i hi j hj ((mem_neighbors rows i j).mpr hEdge)
  · simpa [cost, spokeDeficit, zeroMarkDegreeFiveSpokeCap] using hGlobal.budget

/-- A high-graph isomorphism changes only the indexing of the highs. All
physical vertex sets, independence statements and local floors are inherited. -/
theorem ambient_along_iso {other : Rows} (f : graph other ≃g graph rows)
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes) :
    let e' := f.toEquiv.toEmbedding.trans e
    let spokes' := spokes ∘ f
    DegreeSixAmbient G e' (degreeSixLabel other spokes') ∧
      Bounds other spokes' ∧ univ.map e' = univ.map e := by
  classical
  let e' := f.toEquiv.toEmbedding.trans e
  let spokes' := spokes ∘ f
  have hUniv : (univ : Finset Vertex).map f.toEquiv.toEmbedding = univ := by
    ext z
    simp only [mem_map, mem_univ, true_and, iff_true]
    exact f.toEquiv.surjective z
  have hHigh : univ.map e' = univ.map e := by
    rw [show e' = f.toEquiv.toEmbedding.trans e from rfl, ← Finset.map_map, hUniv]
  have hRel (i j : Vertex) : j ∈ neighbors other i ↔ f j ∈ neighbors rows (f i) := by
    rw [mem_neighbors, mem_neighbors, f.map_rel_iff]
  have hNeighbors (i : Vertex) : (neighbors other i).card = (neighbors rows (f i)).card := by
    have hMapped : (neighbors other i).map f.toEquiv.toEmbedding = neighbors rows (f i) := by
      ext z
      obtain ⟨j, rfl⟩ := f.toEquiv.surjective z
      constructor
      · intro hz
        obtain ⟨k, hk, hkj⟩ := mem_map.mp hz
        exact (hRel i j).mp (f.toEquiv.injective hkj ▸ hk)
      · intro hz
        exact mem_map.mpr ⟨j, (hRel i j).mpr hz, rfl⟩
    simpa only [card_map] using congrArg Finset.card hMapped
  have hGrade (i : Vertex) :
      (degreeSixLabel other spokes').grade i = (degreeSixLabel rows spokes).grade (f i) := by
    simp [hNeighbors, spokes']
  refine ⟨⟨?_, ?_, ?_, h.maxIndependent, h.floors⟩, ⟨?_, ?_, ?_, ?_⟩, hHigh⟩
  · intro i j
    rw [degreeSixLabel_neighbors, hRel, ← degreeSixLabel_neighbors rows spokes]
    exact h.bare (f i) (f j)
  · intro i
    rw [hHigh]
    exact h.spokes (f i)
  · intro z hz
    apply h.lowDegree z
    change z ∉ univ.map e' at hz
    rwa [hHigh] at hz
  · intro i
    rw [hNeighbors]
    exact bounds.degree (f i)
  · intro i
    rw [hGrade]
    exact bounds.grade (f i)
  · exact fun i => bounds.zeroMark (f i)
  · intro i hi
    exact bounds.noTD (f i) ((hGrade i).symm.trans hi)

/-- Coverage of actual sorted topology-250 graphs. The conclusion takes
the same physical XII to a representative labeling with the same high set. -/
theorem represented_ambient_of_formula250_unsat
    (h : DegreeSixAmbient G e (degreeSixLabel rows spokes)) (bounds : Bounds rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K) (hKSize : K.card = 12)
    (hUnsat : formula250.Unsat) :
    ∃ (r : Fin 8) (e' : Vertex ↪ Fin n) (spokes' : Vertex → Nat),
      DegreeSixAmbient G e' (degreeSixLabel (representativeRows r) spokes') ∧
      Bounds (representativeRows r) spokes' ∧ univ.map e' = univ.map e ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ K.card = 12 := by
  obtain ⟨_, _, hw⟩ := ambient_witnesses h bounds hSorted hRoot hKInd hKLocal hKSize
  obtain ⟨r, ⟨f⟩⟩ := represented_of_formula250_unsat hw hUnsat
  obtain ⟨hAmbient, hBounds, hHigh⟩ := ambient_along_iso f h bounds
  exact ⟨r, _, _, hAmbient, hBounds, hHigh, hKInd, hKLocal, hKSize⟩

end Erdos151.Order67.RootCoverageGroup250
