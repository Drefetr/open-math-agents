import Order67ResidualDensityTwelveFourRootLabeling
import Order67ResidualRootBudget
import Order67ResidualRootWidths

/-! Physical-to-labeled count transfer for a minimum-degree root. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A finite side labeling with the stated adjacency relation is an induced
graph isomorphism onto the physical side. -/
noncomputable def residual_root_side_iso {n k : Nat} (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (e : Fin k ↪ Fin n) (hP : univ.map e = P)
    (B : SimpleGraph (Fin k)) (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ B.Adj a b) :
    B ≃g G.induce (P : Set (Fin n)) := by
  let f : Fin k → (P : Set (Fin n)) := fun a => ⟨e a, by rw [← hP]; exact mem_map.mpr ⟨a, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact e.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x.val ∈ univ.map e := by rw [hP]; exact x.property
    obtain ⟨a, _, ha⟩ := mem_map.mp hx
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  intro a b
  exact hAdj a b

open Classical in
/-- Numeric neighbor degrees and selected-mask sizes are exactly the two
physical contact counts in the root-neighbor degree partition. -/
theorem residual_root_labeled_degree_split {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (v : Fin n) (neighbors : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hN : univ.map eN = G.neighborFinset v)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (i : Fin d) :
    G.degree (eN i) = 1 + residualRootNeighborDegree d neighbors i.val +
      (residualRootLabeledSelection G eS eN i.val).card := by
  have hx : G.Adj v (eN i) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [← hN]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hSCount : ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card =
      (residualRootLabeledSelection G eS eN i.val).card := by
    rw [residual_labeled_filter_card eS _ hS]
    simp [residualRootLabeledSelection, i.isLt]
  have hNCount : ((G.neighborFinset v).filter (G.Adj (eN i))).card =
      residualRootNeighborDegree d neighbors i.val := by
    rw [residual_labeled_filter_card eN _ hN, residual_root_neighbor_degree_count]
    rw [← (atlasGraphOfRows (n := d) neighbors).card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [hneighbor]
  rw [residual_root_neighbor_degree G v (eN i) hx, hSCount, hNCount]

open Classical in
/-- Every physical root cut satisfies the nonadjacent-pair width bound. -/
theorem residual_root_labeled_pair_width {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) (neighbors : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hN : univ.map eN = G.neighborFinset v)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j) :
    ResidualRootPairWidthBound s d neighbors
      (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) := by
  intro i j hi hj hij hnon
  let I : Fin d := ⟨i,hi⟩
  let J : Fin d := ⟨j,hj⟩
  have hIJ : I ≠ J := by intro h; exact hij (congrArg Fin.val h)
  have hmiss : ¬ G.Adj (eN I) (eN J) := by
    intro h
    have hb := (residualRootAdj_iff neighbors I J).mpr ((hneighbor I J).mp h)
    rw [hnon] at hb
    contradiction
  have hout (k : Fin d) : eN k ∉ Gᶜ.neighborFinset v := by
    intro h
    have hk : eN k ∈ G.neighborFinset v := by rw [← hN]; exact mem_map.mpr ⟨k, mem_univ _, rfl⟩
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 ((G.mem_neighborFinset _ _).mp hk)
  have hcardS : (Gᶜ.neighborFinset v).card = s := by
    rw [← hS, card_map, card_univ, Fintype.card_fin]
  have h := residual_nonadjacent_pair_crossing_general hG hGc (eN.injective.ne hIJ) hmiss
    (Gᶜ.neighborFinset v) (hout I) (hout J)
  rw [hcardS] at h
  rw [residual_labeled_filter_card eS _ hS, residual_labeled_filter_card eS _ hS] at h
  simp only [residual_root_mask_code_card]
  simpa [residualRootLabeledSelection, hi, hj, I, J] using h

open Classical in
/-- The search's sum of row widths is the physical number of crossing edges. -/
theorem residual_root_labeled_cross_sum {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (v : Fin n) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hN : univ.map eN = G.neighborFinset v) :
    ((List.range d).map fun i => (residualRootLabeledSelection G eS eN i).card).sum =
      ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
  rw [residual_range_sum, ← hN, sum_map]
  apply sum_congr rfl
  intro i hi
  rw [residual_labeled_filter_card eS _ hS]
  simp [residualRootLabeledSelection, i.isLt]

open Classical in
/-- The physical edge limit yields the search's exact remaining cross budget. -/
theorem residual_root_labeled_cross_budget {n s d limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (v : Fin n) (outside neighbors : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hN : univ.map eN = G.neighborFinset v)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hlimit : G.edgeFinset.card ≤ limit) :
    ((List.range d).map fun i => (residualRootLabeledSelection G eS eN i).card).sum ≤
      residualRootEdgeBudget s d outside neighbors limit := by
  let isoS := residual_root_side_iso G _ eS hS (atlasGraphOfRows (n := s) outside)ᶜ hside
  let isoN := residual_root_side_iso G _ eN hN (atlasGraphOfRows (n := d) neighbors) hneighbor
  have hES := isoS.card_edgeFinset_eq
  have hEN := isoN.card_edgeFinset_eq
  have hdeg : G.degree v = d := by
    rw [← G.card_neighborFinset_eq_degree, ← hN, card_map, card_univ, Fintype.card_fin]
  have hpart := residual_root_edge_partition G v
  have hcross := residual_root_labeled_cross_sum v eS eN hS hN
  change G.edgeFinset.card = G.degree v +
    (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card +
    (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card +
    ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hpart
  unfold residualRootEdgeBudget
  omega

open Classical in
/-- An actual minimum-degree root and its atlas-compatible side labelings
produce both the generic cut model and its pair-width strengthening. -/
theorem residual_root_physical_model_and_width {n s d limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) (outside neighbors : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hN : univ.map eN = G.neighborFinset v)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hmin : ∀ x, d ≤ G.degree x) (hlimit : G.edgeFinset.card ≤ limit) :
    let masks := fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)
    ResidualRootCutModel s d outside neighbors (residualRootEdgeBudget s d outside neighbors limit) masks ∧
      ResidualRootPairWidthBound s d neighbors masks := by
  have hdisj : ∀ i a, eN i ≠ eS a := by
    intro i a heq
    have hn : eN i ∈ G.neighborFinset v := by
      rw [← hN]
      exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have hs : eS a ∈ Gᶜ.neighborFinset v := by
      rw [← hS]
      exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
    apply ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hs)).2
    rw [← heq]
    exact (G.mem_neighborFinset _ _).mp hn
  have hdegree : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤
      (residualRootLabeledSelection G eS eN i).card := by
    intro i hi
    have hs := residual_root_labeled_degree_split v neighbors eS eN hS hN hneighbor ⟨i, hi⟩
    have hm := hmin (eN ⟨i, hi⟩)
    change G.degree (eN ⟨i, hi⟩) = 1 + residualRootNeighborDegree d neighbors i +
      (residualRootLabeledSelection G eS eN i).card at hs
    omega
  refine ⟨?_, residual_root_labeled_pair_width hG hGc v neighbors eS eN hS hN hneighbor⟩
  exact residual_root_labeled_cut_model hG hGc outside neighbors eS eN hside hneighbor hdisj hdegree
    (residual_root_labeled_cross_budget v outside neighbors eS eN hS hN hside hneighbor hlimit)

end Erdos151.Order67
