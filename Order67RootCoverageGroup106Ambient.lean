import Order67RootCoverageGroup106Search

/-! Transport an actual ambient XII to the anchored mask search. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  B regular regular_card)

private theorem relabel_old {rows moved : Rows} (q : outside ≃g outside) (p : Equiv.Perm Old)
    (hRows : ∀ i, (rows i).map q.toEquiv.toEmbedding = moved (p i)) (i : Old) :
    rootMaskFinGraphIso q p hRows (oldVertex i) = oldVertex (p i) := by
  change (rootMaskLabelEquiv 5 8).symm
    (rootMaskGraphIso q p hRows (rootMaskLabelEquiv 5 8 (oldVertex i))) = _
  simp [oldVertex, rootMaskGraphIso, Equiv.optionCongr]

private theorem relabel_outside {rows moved : Rows} (q : outside ≃g outside) (p : Equiv.Perm Old)
    (hRows : ∀ i, (rows i).map q.toEquiv.toEmbedding = moved (p i)) (j : Outside) :
    rootMaskFinGraphIso q p hRows (outsideVertex j) = outsideVertex (q j) := by
  change (rootMaskLabelEquiv 5 8).symm
    (rootMaskGraphIso q p hRows (rootMaskLabelEquiv 5 8 (outsideVertex j))) = _
  simp [outsideVertex, rootMaskGraphIso, Equiv.optionCongr]

private theorem ambient_bare {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes))
    (i j : Vertex) : j ∈ neighbors outside rows i ↔ Bare G (emb i) (emb j) := by
  simpa only [degreeSixLabel_neighbors] using h.bare i j

theorem global_projection {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    let S := highLabels emb K
    6 ≤ S.card ∧ (∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) ∧
      globalPrice rows S (fun v => spokeDeficit (neighbors outside rows v).card) ≤ 4 := by
  have hGlobal := (zero_mark_global_rank emb (neighbors outside rows) (ambient_bare h) hInd hSize
    h.lowDegree bounds.degree (fun i => (h.labelGrade i).le.trans (bounds.grade i))
    (fun i => (h.spokes i).le.trans (bounds.zeroMark i))
    (fun i hi => (h.spokes i).le.trans (bounds.noTD i ((h.labelGrade i).symm.trans hi)))
    ((h.floors K hInd hLocal).2.2.2 hSize)).1
  refine ⟨hGlobal.widthLower, ?_, hGlobal.budget⟩
  intro i hi j hj hAdj
  exact hGlobal.independent i hi j hj (mem_filter.mpr ⟨mem_univ _, hAdj⟩)

theorem rows_independent {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) :
    ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k := by
  intro i j hj k hk hjk
  have hj' := (ambient_bare h (oldVertex i) (outsideVertex j)).mp
    (mem_filter.mpr ⟨mem_univ _, (adj_old_outside rows i j).mpr hj⟩)
  have hk' := (ambient_bare h (oldVertex i) (outsideVertex k)).mp
    (mem_filter.mpr ⟨mem_univ _, (adj_old_outside rows i k).mpr hk⟩)
  have he := (ambient_bare h (outsideVertex j) (outsideVertex k)).mp
    (mem_filter.mpr ⟨mem_univ _, (adj_outside_outside rows j k).mpr hjk⟩)
  exact hj'.2 ⟨emb (outsideVertex k), hk'.1.symm, he.1.symm⟩

structure Reindexed {n : Nat} (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) where
  rows : Rows
  spokes : Vertex → Nat
  emb : Vertex ↪ Fin n
  i : Nat
  q : Nat
  e : Bool
  i_le : i ≤ 5
  q_le : q ≤ 4
  q_pos : 0 < q
  width : 6 ≤ i + q + (if e then 1 else 0)
  ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)
  bounds : Bounds outside rows spokes
  rootGrade : (degreeSixLabel outside rows spokes).grade 13 = 10
  pattern : AnchoredPattern i (outsidePrefix q e) rows
  anchoredOld : oldSelected (highLabels emb K) = oldPrefix i
  anchoredOutside : outsideSelected (highLabels emb K) = outsidePrefix q e

theorem reindex_ambient_exact {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hGrade : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    ∃ R : Reindexed G K, R.i = (oldSelected (highLabels emb K)).card ∧
      R.q = (outsideSelected (highLabels emb K) ∩ regular).card ∧
      R.e = decide ((0 : Outside) ∈ outsideSelected (highLabels emb K)) := by
  let S := highLabels emb K
  let O := oldSelected S
  let U := outsideSelected S
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  let k := (U ∩ regular).card
  let e0 := decide ((0 : Outside) ∈ U)
  obtain ⟨hWidth, hI, hBudget⟩ := global_projection h bounds hInd hLocal hSize
  obtain ⟨hRoot, hB⟩ := global_support_B rows S d bounds.degree (fun _ => le_rfl) hI hWidth hBudget
  have hk : 0 < k := card_pos.mpr
    (global_support_meets_regular rows S d bounds.degree (fun _ => le_rfl) hI hWidth hBudget)
  have hK : k ≤ 4 := (card_le_card inter_subset_right).trans regular_card.le
  have hO : O.card ≤ 5 := by simpa using card_le_univ O
  obtain ⟨q, hQ⟩ := outside_anchor hB
  let moved := fun i : Old => (rows i).map q.toEquiv.toEmbedding
  obtain ⟨p, hP, hSorted⟩ := old_anchor moved O
  let rows' := moved ∘ p
  have hRows (i : Old) : (rows i).map q.toEquiv.toEmbedding = rows' (p.symm i) := by
    simp [rows', moved]
  let f := rootMaskFinGraphIso q p.symm hRows
  let emb' := f.symm.toEquiv.toEmbedding.trans emb
  let spokes' : Vertex → Nat := spokes ∘ f.symm
  have hfRoot : f 13 = 13 := rootMaskFinGraphIso_root q p.symm hRows
  have hfOld (i : Old) : f (oldVertex (p i)) = oldVertex i := by
    have hw := relabel_old q p.symm hRows (p i)
    simpa only [p.symm_apply_apply] using hw
  have hfOut (j : Outside) : f (outsideVertex (q.symm j)) = outsideVertex j := by
    have hw := relabel_outside q p.symm hRows (q.symm j)
    simpa only [q.apply_symm_apply] using hw
  obtain ⟨hA, hBounds, _⟩ := RootCoverageAmbient.ambient_along_iso outside f.symm h bounds
  have hNew : DegreeSixAmbient G emb' (degreeSixLabel outside rows' spokes') := hA
  have hNewRoot : (degreeSixLabel outside rows' spokes').grade 13 = 10 := by
    rw [← hNew.labelGrade]
    change bareDegree G (emb (f.symm 13)) = 10
    rw [f.symm_apply_eq.mpr hfRoot.symm, h.labelGrade]
    exact hGrade
  let S' := highLabels emb' K
  have hOld' : oldSelected S' = oldPrefix O.card := by
    ext i
    have hIO : f.symm (oldVertex i) = oldVertex (p i) := f.symm_apply_eq.mpr (hfOld i).symm
    change (i ∈ univ.filter (fun j : Old => oldVertex j ∈ highLabels emb' K)) ↔ _
    simp only [mem_filter, mem_univ, true_and, mem_highLabels]
    change emb (f.symm (oldVertex i)) ∈ K ↔ _
    rw [hIO, ← mem_highLabels, ← hP i]
    simp [O, oldSelected, S]
  have hOut' : outsideSelected S' = outsidePrefix k e0 := by
    rw [← hQ]
    ext j
    have hJO : f.symm (outsideVertex j) = outsideVertex (q.symm j) := f.symm_apply_eq.mpr (hfOut j).symm
    change (j ∈ univ.filter (fun u : Outside => outsideVertex u ∈ highLabels emb' K)) ↔ _
    simp only [mem_filter, mem_univ, true_and, mem_highLabels, mem_map_equiv]
    change emb (f.symm (outsideVertex j)) ∈ K ↔ _
    rw [hJO]
    change emb (outsideVertex (q.symm j)) ∈ K ↔ q.symm j ∈ outsideSelected S
    simp only [outsideSelected, mem_filter, mem_univ, true_and]
    exact (mem_highLabels emb K (outsideVertex (q.symm j))).symm
  obtain ⟨hW', hI', hBudget'⟩ := global_projection hNew hBounds hInd hLocal hSize
  have hRoot' : rootVertex ∉ S' := by
    apply (global_support_B rows' S' _ hBounds.degree (fun _ => le_rfl) hI' hW' hBudget').1
  have hOutCard : (outsidePrefix k e0).card = k + (if e0 then 1 else 0) := by
    have hNo : (0 : Outside) ∉ regularPrefix k := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
    cases e0 <;> simp [outsidePrefix, hNo, regularPrefix_card hK]
  have hWidth' : 6 ≤ O.card + k + (if e0 then 1 else 0) := by
    have hParts := selected_card S'
    rw [if_neg hRoot', Nat.zero_add, hOld', hOut', oldPrefix_card hO, hOutCard] at hParts
    change 6 ≤ S'.card at hW'
    omega
  refine ⟨⟨rows', spokes', emb', O.card, k, e0, hO, hK, hk, hWidth', hNew, hBounds, hNewRoot,
    ⟨hBounds.degree, rows_independent hNew, ?_, ?_, ?_⟩, hOld', hOut'⟩, rfl, rfl, rfl⟩
  · intro i j hLe hSame
    apply hSorted i j hLe
    rw [hP i, hP j]
    simpa [oldPrefix] using hSame
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj hu
    have hi' : i ∈ oldSelected S' := by rw [hOld']; exact mem_filter.mpr ⟨mem_univ _, hi⟩
    have hu' : j ∈ outsideSelected S' := hOut'.symm ▸ hu
    exact hI' _ (mem_filter.mp hi').2 _ (mem_filter.mp hu').2 ((adj_old_outside rows' i j).mpr hj)
  · intro z
    exact (prefixPrice_le hOld' hOut' hO hRoot' hBounds.degree z).trans hBudget'

theorem reindex_ambient {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hGrade : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : Nonempty (Reindexed G K) := by
  obtain ⟨R, _⟩ := reindex_ambient_exact h bounds hGrade hInd hLocal hSize
  exact ⟨R⟩

end Erdos151.Order67.RootCoverageGroup106
