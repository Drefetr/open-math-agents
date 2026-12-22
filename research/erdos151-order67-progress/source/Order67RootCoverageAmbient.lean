import Order67RootCoverageCircuit
import Order67HighAmbientIso
import Order67SoleIsolateDegreeSixAmbient
import Order67ZeroMarkGlobalRank
import Order67ZeroMarkPRootRank

/-! Ambient witnesses and relabeling for the rooted coverage circuit. -/

namespace Erdos151.Order67.RootCoverageAmbient

open Finset SimpleGraph RootCoverageCircuit

variable (B : SimpleGraph Outside) [DecidableRel B.Adj]

def degreeSixLabel (rows : Rows) (spokes : Vertex → Nat) : DegreeSixLabel where
  mask i := rootMaskCode (neighbors B rows i)
  spokes := spokes

@[simp] theorem degreeSixLabel_neighbors (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel B rows spokes).neighbors i = neighbors B rows i := by
  ext j
  simp [DegreeSixLabel.neighbors, degreeSixLabel]

@[simp] theorem degreeSixLabel_grade (rows : Rows) (spokes : Vertex → Nat) (i : Vertex) :
    (degreeSixLabel B rows spokes).grade i = (neighbors B rows i).card + spokes i := by
  rw [DegreeSixLabel.grade, degreeSixLabel_neighbors]
  rfl

private theorem mem_neighbors (rows : Rows) (i j : Vertex) :
    j ∈ neighbors B rows i ↔ (graph B rows).Adj i j := by simp [neighbors]

theorem mem_degreeSixLabel_neighbors (rows : Rows) (spokes : Vertex → Nat) (i j : Vertex) :
    j ∈ (degreeSixLabel B rows spokes).neighbors i ↔ (graph B rows).Adj i j := by
  rw [degreeSixLabel_neighbors, mem_neighbors]

/-- The pointwise degree and spoke bounds used by the two terminal screens. -/
structure Bounds (rows : Rows) (spokes : Vertex → Nat) : Prop where
  degree : ∀ i, (neighbors B rows i).card ≤ 5
  grade : ∀ i, (degreeSixLabel B rows spokes).grade i ≤ 10
  zeroMark : ∀ i, spokes i ≤ 7
  noTD : ∀ i, (degreeSixLabel B rows spokes).grade i = 10 → spokes i ≤ 5

theorem Bounds.spokes_le_cap {rows : Rows} {spokes : Vertex → Nat} (h : Bounds B rows spokes) (i : Vertex) :
    spokes i ≤ zeroMarkDegreeFiveSpokeCap (neighbors B rows i).card :=
  zero_mark_degree_five_spokes_le_cap (h.degree i)
    ((degreeSixLabel_grade B rows spokes i).symm ▸ h.grade i) (h.zeroMark i)
    (fun hi => h.noTD i ((degreeSixLabel_grade B rows spokes i).trans hi))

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

private theorem neighbors_root (rows : Rows) : neighbors B rows 13 = oldRange := by
  ext j
  rw [mem_neighbors, mem_oldRange]
  change (rootMaskGraph B rows).Adj (rootMaskLabelEquiv 5 8 (Fin.last 13))
    (rootMaskLabelEquiv 5 8 j) ↔ isOld (rootMaskLabelEquiv 5 8 j) = true
  rw [rootMaskLabelEquiv_root]
  rcases rootMaskLabelEquiv 5 8 j with _ | (_ | _) <;> simp [isOld] <;> first | rfl | trivial | exact id

private theorem neighbors_root_card (rows : Rows) : (neighbors B rows 13).card = 5 := by
  simp [neighbors_root, oldRange]

omit [DecidableRel B.Adj] in
private theorem outside_graph_adj (rows : Rows) (i j : Outside) :
    (graph B rows).Adj (outsideEmbedding i) (outsideEmbedding j) ↔ B.Adj i j := by
  change (rootMaskGraph B rows).Adj
    (rootMaskLabelEquiv 5 8 (Fin.natAdd 5 i).castSucc)
    (rootMaskLabelEquiv 5 8 (Fin.natAdd 5 j).castSucc) ↔ B.Adj i j
  simp only [rootMaskLabelEquiv_outside]
  rfl

omit [DecidableRel B.Adj] in
private theorem old_outside_graph_adj (rows : Rows) (i : Old) (j : Outside) :
    (graph B rows).Adj (oldEmbedding i) (outsideEmbedding j) ↔ j ∈ rows i :=
  rootMaskFinGraph_adj_old_outside B rows i j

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
    cost B rows true S = (∑ i ∈ S, (7 - zeroMarkDegreeFiveSpokeCap (neighbors B rows i).card)) +
      ∑ j ∈ (univ \ S).erase 13, (2 - (S ∩ neighbors B rows j).card) := by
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

private theorem ambient_bare (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) (i j : Vertex) :
    j ∈ neighbors B rows i ↔ Bare G (e i) (e j) := by
  simpa only [degreeSixLabel_neighbors] using h.bare i j

private theorem ambient_independent_rows (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) :
    ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ B.Adj j k := by
  intro i j hj k hk hjk
  have hEdge a ha : Bare G (e (oldEmbedding i)) (e (outsideEmbedding a)) :=
    (ambient_bare B h _ _).mp ((mem_neighbors B rows _ _).mpr ((old_outside_graph_adj B rows i a).mpr ha))
  have hCross := (ambient_bare B h _ _).mp ((mem_neighbors B rows _ _).mpr ((outside_graph_adj B rows j k).mpr hjk))
  exact (hEdge j hj).2 ⟨e (outsideEmbedding k), (hEdge k hk).1.symm, hCross.1.symm⟩

/-- An actual XII and a rooted bare ten give the two witnesses of the
compiled formula. A centered ordinary terminal is obtained from the
bare ten using the ambient independence and local-floor bounds. -/
theorem ambient_witnesses
    (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) (bounds : Bounds B rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel B rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hKInd : G.IsIndepSet K) (hKLocal : OrdinaryLocal G K) (hKSize : K.card = 12) :
    ∃ (T : Finset (Fin n)) (r : Fin 7),
      Witnesses B rows (fun side => highLabels e (if side then T else K)) r := by
  classical
  let I := bareNeighborhood G (e 13)
  let cap := fun i => zeroMarkDegreeFiveSpokeCap (neighbors B rows i).card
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
    obtain ⟨_, h10, h11, h12⟩ := h.floors T hTInd hTLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hMoves with rfl | rfl | rfl
    · simpa using h10 (by omega)
    · simpa using h11 (by omega)
    · simpa using h12 (by omega)
  have hSpoke (i : Vertex) : bareContacts G (univ \ univ.map e) (e i) = spokes i := h.spokes i
  have hCap (i : Vertex) : spokes i ≤ cap i := bounds.spokes_le_cap B i
  obtain ⟨hOmit, hIndependent, hMenu⟩ := zero_mark_root_p_rank e (neighbors B rows)
    (degreeSixLabel B rows spokes).grade spokes cap (ambient_bare B h) h.labelGrade hSpoke
    hISize (neighbors_root_card B rows) hOld hTInd hChain h.lowDegree bounds.grade bounds.zeroMark bounds.noTD hCap hm hTFloor
  let S := highLabels e T
  have hP : (neighbors B rows 13 ∩ S).card = oldCount S := by
    rw [neighbors_root, oldCount_eq, inter_comm]
  have hW := support_partition S hOmit
  rw [hP, hW, ← root_cost_eq B rows S] at hMenu
  obtain ⟨r, hROld, hROutside, hRCost⟩ := root_rank_index hMenu
  have hGlobal := (zero_mark_global_rank e (neighbors B rows) (ambient_bare B h) hKInd hKSize
    h.lowDegree bounds.degree (fun i => (h.labelGrade i).le.trans (bounds.grade i))
    (fun i => (hSpoke i).le.trans (bounds.zeroMark i))
    (fun i hi => (hSpoke i).le.trans (bounds.noTD i ((h.labelGrade i).symm.trans hi)))
    ((h.floors K hKInd hKLocal).2.2.2 hKSize)).1
  refine ⟨T, r, ⟨bounds.degree, ambient_independent_rows B h, hSorted, ?_, hGlobal.widthLower,
    hGlobal.widthUpper, ?_, hOmit, hROld, hROutside, hRCost⟩⟩
  · intro side i hi j hj
    cases side
    · exact fun hEdge => hGlobal.independent i hi j hj ((mem_neighbors B rows i j).mpr hEdge)
    · exact fun hEdge => hIndependent i hi j hj ((mem_neighbors B rows i j).mpr hEdge)
  · simpa [cost, spokeDeficit, zeroMarkDegreeFiveSpokeCap] using hGlobal.budget

/-- A high-graph isomorphism changes only the indexing of the highs. All
physical vertex sets, independence statements and local floors are inherited. -/
theorem ambient_along_iso {other : Rows} (f : graph B other ≃g graph B rows)
    (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) (bounds : Bounds B rows spokes) :
    let e' := f.toEquiv.toEmbedding.trans e
    let spokes' := spokes ∘ f
    DegreeSixAmbient G e' (degreeSixLabel B other spokes') ∧
      Bounds B other spokes' ∧ univ.map e' = univ.map e := by
  have hRel (i j : Vertex) : j ∈ (degreeSixLabel B other (spokes ∘ f)).neighbors i ↔
      f j ∈ (degreeSixLabel B rows spokes).neighbors (f i) := by
    rw [degreeSixLabel_neighbors, degreeSixLabel_neighbors, mem_neighbors, mem_neighbors, f.map_rel_iff]
  obtain ⟨hAmbient, hHigh, _, hCard, hGrade⟩ :=
    degreeSix_ambient_along_equiv f.toEquiv h hRel (fun _ => rfl)
  refine ⟨hAmbient, ⟨?_, ?_, ?_, ?_⟩, hHigh⟩
  · intro i
    rw [← degreeSixLabel_neighbors B other (spokes ∘ f), hCard, degreeSixLabel_neighbors]
    exact bounds.degree (f i)
  · intro i
    rw [hGrade]
    exact bounds.grade (f i)
  · exact fun i => bounds.zeroMark (f i)
  · intro i hi
    exact bounds.noTD (f i) ((hGrade i).symm.trans hi)

/-- Relabel the outside graph and sort the old masks, retaining the physical
high set and the grade-ten root. -/
theorem ambient_to_sorted {A : SimpleGraph Outside} [DecidableRel A.Adj]
    (iso : A ≃g B) (h : DegreeSixAmbient G e (degreeSixLabel A rows spokes))
    (bounds : Bounds A rows spokes) (hRoot : (degreeSixLabel A rows spokes).grade 13 = 10) :
    ∃ (sorted : Rows) (e' : Vertex ↪ Fin n) (spokes' : Vertex → Nat),
      Monotone (rootMaskCode ∘ sorted) ∧
      DegreeSixAmbient G e' (degreeSixLabel B sorted spokes') ∧ Bounds B sorted spokes' ∧
      univ.map e' = univ.map e ∧ (degreeSixLabel B sorted spokes').grade 13 = 10 := by
  obtain ⟨sorted, p, hRows, hSorted⟩ := root_mask_exists_sorted_rows iso rows
  let f : graph A rows ≃g graph B sorted := rootMaskFinGraphIso iso p hRows
  let g : Vertex ≃ Vertex := f.symm.toEquiv
  let spokes' : Vertex → Nat := spokes ∘ g
  have hRel (i j : Vertex) : j ∈ (degreeSixLabel B sorted spokes').neighbors i ↔
      g j ∈ (degreeSixLabel A rows spokes).neighbors (g i) := by
    rw [degreeSixLabel_neighbors, degreeSixLabel_neighbors, mem_neighbors, mem_neighbors]
    exact f.symm.map_rel_iff.symm
  obtain ⟨hAmbient, hHigh, _, hCard, hGrade⟩ :=
    degreeSix_ambient_along_equiv g h hRel (fun _ => rfl)
  have hBounds : Bounds B sorted spokes' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [← degreeSixLabel_neighbors B sorted spokes', hCard, degreeSixLabel_neighbors]
      exact bounds.degree (g i)
    · intro i
      rw [hGrade]
      exact bounds.grade (g i)
    · exact fun i => bounds.zeroMark (g i)
    · intro i hi
      exact bounds.noTD (g i) ((hGrade i).symm.trans hi)
  have hfRoot : f 13 = 13 := rootMaskFinGraphIso_root iso p hRows
  have hgRoot : g 13 = 13 := by
    apply f.toEquiv.injective
    change f (f.symm 13) = f 13
    rw [f.apply_symm_apply, hfRoot]
  exact ⟨sorted, g.toEmbedding.trans e, spokes', hSorted, hAmbient, hBounds, hHigh,
    (hGrade 13).trans (hgRoot.symm ▸ hRoot)⟩

/-- A sound catalogue cover transports the ambient graph to one of its
representatives with the same physical highs and actual XII. -/
theorem represented_ambient {count : Nat} {representative : Fin count → Rows}
    (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) (bounds : Bounds B rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel B rows spokes).grade 13 = 10)
    {K : Finset (Fin n)} (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (hCoverage : ∀ {R selected rank}, Witnesses B R selected rank →
      ∃ r, Nonempty (graph B (representative r) ≃g graph B R)) :
    ∃ (r : Fin count) (e' : Vertex ↪ Fin n) (spokes' : Vertex → Nat),
      DegreeSixAmbient G e' (degreeSixLabel B (representative r) spokes') ∧
      Bounds B (representative r) spokes' ∧ univ.map e' = univ.map e := by
  obtain ⟨_, _, hw⟩ := ambient_witnesses B h bounds hSorted hRoot hInd hLocal hSize
  obtain ⟨r, ⟨f⟩⟩ := hCoverage hw
  exact ⟨r, _, _, ambient_along_iso B f h bounds⟩

end Erdos151.Order67.RootCoverageAmbient
