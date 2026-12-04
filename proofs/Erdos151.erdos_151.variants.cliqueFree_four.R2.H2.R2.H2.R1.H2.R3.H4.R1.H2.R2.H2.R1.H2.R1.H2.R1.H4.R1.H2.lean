import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! The triangle-free sides of the rooted cut have no independent four. Their possible
adjacency matrices are classified once at orders four, seven and eight. Bits are
numbered by row times the order plus the column after a permutation of the vertices.
The other two children use only the orders their respective root degrees require. -/

/- Order67TriangleFreeAtlasCoverage -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def AtlasTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

def deleteLastGraph {n : Nat} (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) where
  Adj i j := G.Adj (Fin.castSucc i) (Fin.castSucc j)
  symm := ⟨fun i j h => G.adj_symm h⟩
  loopless := ⟨fun i => G.irrefl⟩

noncomputable def lastNeighborMask {n : Nat} (G : SimpleGraph (Fin (n + 1))) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => G.Adj (Fin.castSucc i) (Fin.last n)

private def insertLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

def insertLastGraph {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := insertLastAdj G M
  symm := ⟨by
    intro i j h
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases <;> simpa [insertLastAdj] using h
    | cast i =>
        cases j using Fin.lastCases with
        | last => simpa [insertLastAdj] using h
        | cast j =>
            have h' : G.Adj i j := by simpa [insertLastAdj] using h
            simpa [insertLastAdj] using G.adj_symm h'⟩
  loopless := ⟨by
    intro i
    cases i using Fin.lastCases with
    | last => simp [insertLastAdj]
    | cast i => simp [insertLastAdj, G.irrefl]⟩

def AtlasIndependentMask {V : Type*} (G : SimpleGraph V) (M : Finset V) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, ¬ G.Adj i j

private def liftLastEquiv {n : Nat} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (e i))
  invFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (e.symm i))
  left_inv := by
    intro i
    cases i using Fin.lastCases <;> simp
  right_inv := by
    intro i
    cases i using Fin.lastCases <;> simp

private def transportLastMask {n : Nat} {G R : SimpleGraph (Fin n)}
    (e : G ≃g R) (M : Finset (Fin n)) :
    Finset (Fin n) := M.map e.toEquiv.toEmbedding

private def liftLastGraphIso {n : Nat} {G R : SimpleGraph (Fin n)}
    (e : G ≃g R) (M : Finset (Fin n)) :
    insertLastGraph G M ≃g insertLastGraph R (transportLastMask e M) where
  toEquiv := liftLastEquiv e.toEquiv
  map_rel_iff' := by
    have hMask (i : Fin n) : i ∈ M ↔ e i ∈ transportLastMask e M := by
      constructor
      · intro hi
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
        have : j = i := e.toEquiv.injective hji
        simpa [this] using hj
    intro i j
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases <;>
          simp [insertLastGraph, insertLastAdj, liftLastEquiv, hMask]
    | cast i =>
        cases j using Fin.lastCases with
        | last => simp [insertLastGraph, insertLastAdj, liftLastEquiv, hMask]
        | cast j =>
            simp [insertLastGraph, insertLastAdj, liftLastEquiv, e.map_rel_iff]

private theorem deleteLast_triangleFree {n : Nat} {G : SimpleGraph (Fin (n + 1))}
    (hG : AtlasTriangleFree G) : AtlasTriangleFree (deleteLastGraph G) := by
  intro a b c hab hbc hca
  exact hG (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) hab hbc hca

private theorem lastNeighborMask_independent {n : Nat} {G : SimpleGraph (Fin (n + 1))}
    (hG : AtlasTriangleFree G) :
    AtlasIndependentMask (deleteLastGraph G) (lastNeighborMask G) := by
  classical
  intro i hi j hj hij
  have hLastI : G.Adj (Fin.castSucc i) (Fin.last n) := by simpa [lastNeighborMask] using hi
  have hLastJ : G.Adj (Fin.castSucc j) (Fin.last n) := by simpa [lastNeighborMask] using hj
  have hBase : (deleteLastGraph G).Adj i j := by simpa [deleteLastGraph] using hij
  exact hG (Fin.castSucc i) (Fin.castSucc j) (Fin.last n) hBase hLastJ
    (G.adj_symm hLastI)

private theorem graph_eq_insertLast {n : Nat} (G : SimpleGraph (Fin (n + 1))) :
    G = insertLastGraph (deleteLastGraph G) (lastNeighborMask G) := by
  classical
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [insertLastGraph, insertLastAdj, deleteLastGraph, lastNeighborMask] <;>
      (constructor <;> intro h <;> exact G.adj_symm h)

theorem triangle_free_atlas_coverage_step {n : Nat}
    (representatives : List (SimpleGraph (Fin n)))
    (nextRepresentatives : List (SimpleGraph (Fin (n + 1))))
    (hBase : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B →
      ∃ R, R ∈ representatives ∧ Nonempty (B ≃g R))
    (hInsert : ∀ R, R ∈ representatives → ∀ M : Finset (Fin n),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ nextRepresentatives ∧
        Nonempty (insertLastGraph R M ≃g Q))
    (G : SimpleGraph (Fin (n + 1))) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ nextRepresentatives ∧ Nonempty (G ≃g Q) := by
  let B := deleteLastGraph G
  let M := lastNeighborMask G
  obtain ⟨R, hR, hIso⟩ := hBase B (deleteLast_triangleFree hG)
  let M' := transportLastMask hIso.some M
  have hM : AtlasIndependentMask B M := lastNeighborMask_independent hG
  have hM' : AtlasIndependentMask R M' := by
    intro i hi j hj hEdge
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    exact hM a ha b hb ((hIso.some.map_rel_iff).mp hEdge)
  obtain ⟨Q, hQ, hCover⟩ := hInsert R hR M' hM'
  have hGraphEq : G = insertLastGraph B M := graph_eq_insertLast G
  have hBaseLift : insertLastGraph B M ≃g insertLastGraph R M' :=
    liftLastGraphIso hIso.some M
  have hStart : G ≃g insertLastGraph B M := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    simpa [hGraphEq]
  exact ⟨Q, hQ, ⟨hStart.trans (hBaseLift.trans hCover.some)⟩⟩

/-- Deleting the last vertex and transporting through the parent isomorphism preserves
complement four-clique freeness, so insertion certificates need only eligible parents
and eligible extensions. -/
theorem triangle_free_k4_complement_atlas_coverage_step {n : Nat}
    (representatives : List (SimpleGraph (Fin n)))
    (nextRepresentatives : List (SimpleGraph (Fin (n + 1))))
    (hBase : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ R, R ∈ representatives ∧ Nonempty (B ≃g R))
    (hInsert : ∀ R, R ∈ representatives → Rᶜ.CliqueFree 4 → ∀ M : Finset (Fin n),
      AtlasIndependentMask R M → (insertLastGraph R M)ᶜ.CliqueFree 4 →
      ∃ Q, Q ∈ nextRepresentatives ∧
        Nonempty (insertLastGraph R M ≃g Q))
    (G : SimpleGraph (Fin (n + 1))) (hG : AtlasTriangleFree G) (hNoFour : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ nextRepresentatives ∧ Nonempty (G ≃g Q) := by
  let B := deleteLastGraph G
  let M := lastNeighborMask G
  let inclusion : B ↪g G := ⟨Fin.castSuccEmb, Iff.rfl⟩
  have hB : Bᶜ.CliqueFree 4 := hNoFour.comap (SimpleGraph.Embedding.complEquiv inclusion).isContained
  obtain ⟨R, hR, hIso⟩ := hBase B (deleteLast_triangleFree hG) hB
  have hRNoFour : Rᶜ.CliqueFree 4 :=
    hB.comap (SimpleGraph.Embedding.complEquiv hIso.some.symm.toEmbedding).isContained
  let M' := transportLastMask hIso.some M
  have hM : AtlasIndependentMask B M := lastNeighborMask_independent hG
  have hM' : AtlasIndependentMask R M' := by
    intro i hi j hj hEdge
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    exact hM a ha b hb ((hIso.some.map_rel_iff).mp hEdge)
  have hGraphEq : G = insertLastGraph B M := graph_eq_insertLast G
  have hBaseLift : insertLastGraph B M ≃g insertLastGraph R M' :=
    liftLastGraphIso hIso.some M
  have hStart : G ≃g insertLastGraph B M := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    simpa [hGraphEq]
  let toInserted : G ≃g insertLastGraph R M' := hStart.trans hBaseLift
  have hInsertedNoFour : (insertLastGraph R M')ᶜ.CliqueFree 4 :=
    hNoFour.comap (SimpleGraph.Embedding.complEquiv toInserted.symm.toRelEmbedding).isContained
  obtain ⟨Q, hQ, hCover⟩ := hInsert R hR hRNoFour M' hM' hInsertedNoFour
  exact ⟨Q, hQ, ⟨toInserted.trans hCover.some⟩⟩


end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightBase -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def atlasGraphOfRows {n : Nat} (rows : Array Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true)
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance {n : Nat} (rows : Array Nat) : DecidableRel (atlasGraphOfRows (n := n) rows).Adj := by
  intro i j
  change Decidable (i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true))
  infer_instance

def atlasLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

def atlasInsertGraph {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := atlasLastAdj G M
  symm := ⟨by
    intro i j h
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases <;> simpa [atlasLastAdj] using h
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa [atlasLastAdj] using h
      | cast j =>
        have h' : G.Adj i j := by simpa [atlasLastAdj] using h
        simpa [atlasLastAdj] using G.adj_symm h'⟩
  loopless := ⟨by
    intro i
    cases i using Fin.lastCases with
    | last => simp [atlasLastAdj]
    | cast i => simp [atlasLastAdj, G.irrefl]⟩

instance {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    [DecidableRel G.Adj] : DecidableRel (atlasInsertGraph G M).Adj := by
  intro i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance
  | cast i =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance

def atlasInsertGraphIso {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    atlasInsertGraph G M ≃g insertLastGraph G M where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro i j; rfl

def atlasMaskOfNat (n : Nat) (mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val = true

def atlasPermAt (N : Nat) (p : Array Nat) (i : Nat) : Nat :=
  (p[i]?.getD 0) % N

def atlasArrayEquiv {N : Nat} (hN : 0 < N) (p inv : Array Nat)
    (hLeft : ∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val)
    (hRight : ∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) :
    Fin N ≃ Fin N where
  toFun i := ⟨atlasPermAt N p i.val, Nat.mod_lt _ hN⟩
  invFun i := ⟨atlasPermAt N inv i.val, Nat.mod_lt _ hN⟩
  left_inv := by
    intro i
    apply Fin.ext
    exact hLeft i
  right_inv := by
    intro i
    apply Fin.ext
    exact hRight i

end Erdos151.Order67

end

/- Order67ResidualRootCut -/

section

namespace Erdos151.Order67

def residualRootAdj (rows : Array Nat) (i j : Nat) : Bool :=
  i != j && ((rows[i]?.getD 0).testBit j || (rows[j]?.getD 0).testBit i)

theorem residualRootAdj_iff {n : Nat} (rows : Array Nat) (i j : Fin n) :
    residualRootAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows).Adj i j := by
  simp [residualRootAdj, atlasGraphOfRows, Fin.ext_iff]

def residualRootOutsideAdj (rows : Array Nat) (i j : Nat) : Bool :=
  i != j && !residualRootAdj rows i j

theorem residualRootOutsideAdj_iff {n : Nat} (rows : Array Nat) (i j : Fin n) :
    residualRootOutsideAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows)ᶜ.Adj i j := by
  simp [residualRootOutsideAdj, Bool.eq_false_iff, residualRootAdj_iff, SimpleGraph.compl_adj, Fin.ext_iff]

def residualRootPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i, j) else none

def residualRootTriples (n : Nat) : List (Nat × Nat × Nat) :=
  (residualRootPairs n).flatMap fun (i, j) => (List.range n).filterMap fun k =>
    if j < k then some (i, j, k) else none

def residualRootMaskCard (s m : Nat) : Nat := ((List.range s).filter m.testBit).length

def residualRootNeighborDegree (d : Nat) (neighbors : Array Nat) (i : Nat) : Nat :=
  ((List.range d).filter (residualRootAdj neighbors i)).length

def residualRootOutsideTriangles (s : Nat) (outside : Array Nat) : List (Nat × Nat × Nat) :=
  (residualRootTriples s).filter fun (a, b, c) =>
    residualRootOutsideAdj outside a b && residualRootOutsideAdj outside a c &&
      residualRootOutsideAdj outside b c

def residualRootRowCheck (s d : Nat) (outside neighbors : Array Nat) (i m : Nat) : Bool :=
  decide (d - 1 - residualRootNeighborDegree d neighbors i ≤ residualRootMaskCard s m) &&
    (residualRootOutsideTriangles s outside).all fun (a, b, c) =>
      !(m.testBit a && m.testBit b && m.testBit c)

def residualRootIntersectionCheck (s : Nat) (outside : Array Nat) (common : Nat) : Bool :=
  ((residualRootPairs s).filter fun (a, b) => residualRootOutsideAdj outside a b).all
    fun (a, b) => !(common.testBit a && common.testBit b)

def residualRootUnionCheck (s : Nat) (outside : Array Nat) (touched : Nat) : Bool :=
  ((residualRootPairs s).filter fun (a, b) => residualRootAdj outside a b).all
    fun (a, b) => touched.testBit a || touched.testBit b

def residualRootPairCheck (s : Nat) (outside neighbors : Array Nat) (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootIntersectionCheck s outside (m &&& other)
  else residualRootUnionCheck s outside (m ||| other)

structure ResidualRootCutModel (s d : Nat) (outside neighbors : Array Nat) (budget : Nat)
    (masks : Nat → Nat) : Prop where
  maskBound : ∀ i < d, masks i < 2^s
  rowsOK : ∀ i < d, residualRootRowCheck s d outside neighbors i (masks i) = true
  pairsOK : ∀ i j, i < d → j < d → i ≠ j →
    residualRootPairCheck s outside neighbors i j (masks i) (masks j) = true
  budgetOK : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum ≤ budget

theorem residual_root_mask_card_le_size (s mask : Nat) : residualRootMaskCard s mask ≤ s := by
  simpa [residualRootMaskCard] using List.length_filter_le (p := mask.testBit) (List.range s)

theorem ResidualRootCutModel.min_width {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks) (i : Nat)
    (hi : i < d) :
    d - 1 - residualRootNeighborDegree d neighbors i ≤ residualRootMaskCard s (masks i) := by
  have h := model.rowsOK i hi
  simp only [residualRootRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

def residualRootPackedLookup (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1

def ResidualRootPackedTablesValid (s : Nat) (outside : Array Nat) (common touching : Nat) : Prop :=
  ∀ i : Fin (2^s), residualRootPackedLookup common i.val = residualRootIntersectionCheck s outside i.val ∧
    residualRootPackedLookup touching i.val = residualRootUnionCheck s outside i.val

end Erdos151.Order67

end

/- Order67ResidualRootWidths -/

section

namespace Erdos151.Order67

def residualRootEdgeBudget (s d : Nat) (outside neighbors : Array Nat) (limit : Nat) : Nat :=
  limit - (d + (atlasGraphOfRows (n := s) outside)ᶜ.edgeFinset.card +
    (atlasGraphOfRows (n := d) neighbors).edgeFinset.card)

private def widthSuffixes (s d : Nat) (neighbors : Array Nat) :
    Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | count + 1, start, budget =>
      let reserve := ((List.range' (start + 1) count).map fun i =>
        d - 1 - residualRootNeighborDegree d neighbors i).sum
      ((List.range (min s (budget - reserve) + 1)).filter fun w =>
        decide (d - 1 - residualRootNeighborDegree d neighbors start ≤ w)).flatMap fun w =>
          (widthSuffixes s d neighbors count (start + 1) (budget - w)).map (w :: ·)

private theorem width_suffix_mem {s d : Nat} {neighbors : Array Nat} (width : Nat → Nat)
    (hLow : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤ width i)
    (hUp : ∀ i < d, width i ≤ s) (count start budget : Nat) (hLast : start + count ≤ d)
    (hBudget : ((List.range' start count).map width).sum ≤ budget) :
    (List.range' start count).map width ∈ widthSuffixes s d neighbors count start budget := by
  induction count generalizing start budget with
  | zero => simp [widthSuffixes]
  | succ count ih =>
      have hi : start < d := by omega
      rw [List.range'_succ, List.map_cons, List.sum_cons] at hBudget
      rw [List.range'_succ, List.map_cons, widthSuffixes]
      apply List.mem_flatMap.mpr
      refine ⟨width start, ?_, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
      · apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr ?_, decide_eq_true (hLow start hi)⟩
        have h := hUp start hi
        have hReserve := List.sum_le_sum (l := List.range' (start + 1) count)
          (f := fun i => d - 1 - residualRootNeighborDegree d neighbors i) (g := width) (by
            intro i hi
            obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi
            exact hLow i (by omega))
        simp only [Nat.lt_succ_iff, le_min_iff]
        omega
      · exact ih (start + 1) (budget - width start) (by omega) (by omega)

private def widthPairOK (s d : Nat) (neighbors : Array Nat) (widths : List Nat) : Bool :=
  (residualRootPairs d).all fun (i, j) =>
    residualRootAdj neighbors i j ||
      decide (s ≤ widths[i]?.getD 0 + widths[j]?.getD 0 + 3)

def residualRootWidthCandidates (s d : Nat) (neighbors : Array Nat) (budget : Nat) : List (List Nat) :=
  (widthSuffixes s d neighbors d 0 budget).filter (widthPairOK s d neighbors)

def ResidualRootPairWidthBound (s d : Nat) (neighbors : Array Nat) (masks : Nat → Nat) : Prop :=
  ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = false →
    s ≤ residualRootMaskCard s (masks i) + residualRootMaskCard s (masks j) + 3

private theorem mapped_width_at {d : Nat} (widths : Nat → Nat) {i : Nat} (hi : i < d) :
    (((List.range d).map widths)[i]?.getD 0) = widths i := by
  simp [List.getElem?_range hi]

theorem residual_root_model_widths_mem {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks) :
    (List.range d).map (fun i => residualRootMaskCard s (masks i)) ∈
      residualRootWidthCandidates s d neighbors budget := by
  let width (i : Nat) := residualRootMaskCard s (masks i)
  apply List.mem_filter.mpr
  constructor
  · simpa only [List.range_eq_range'] using
      width_suffix_mem width model.min_width (fun i _ => residual_root_mask_card_le_size s (masks i))
        d 0 budget (by omega) (by simpa only [← List.range_eq_range'] using model.budgetOK)
  · apply List.all_eq_true.mpr
    intro (i, j) hp
    have h : i < d ∧ j < d ∧ i < j := by
      simpa [residualRootPairs, List.mem_flatMap, List.mem_filterMap] using hp
    change (residualRootAdj neighbors i j || decide
      (s ≤ ((List.range d).map width)[i]?.getD 0 + ((List.range d).map width)[j]?.getD 0 + 3)) = true
    rw [mapped_width_at width h.1, mapped_width_at width h.2.1]
    cases he : residualRootAdj neighbors i j
    · simp only [Bool.false_or, decide_eq_true_eq]
      exact pairWidth i j h.1 h.2.1 (Nat.ne_of_lt h.2.2) he
    · simp

end Erdos151.Order67

end

/- Order67TenResidueRootedSearch -/

section

namespace Erdos151.Order67.TenResidueRooted

private def packedPair (neighbors : Array Nat) (common touching : Nat)
    (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootPackedLookup common (m &&& other)
  else residualRootPackedLookup touching (m ||| other)

private theorem packedPair_eq {s : Nat} {outside neighbors : Array Nat} {common touching i j m other : Nat}
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (hm : m < 2^s) (ho : other < 2^s) :
    packedPair neighbors common touching i j m other = residualRootPairCheck s outside neighbors i j m other := by
  have hc := (tables ⟨m &&& other, Nat.and_lt_two_pow m ho⟩).1
  have ht := (tables ⟨m ||| other, Nat.or_lt_two_pow hm ho⟩).2
  simpa [packedPair, residualRootPairCheck] using
    congrArg₂ (fun a b => if residualRootAdj neighbors i j then a else b) hc ht

private def checkCompletions (pair : Nat → Nat → Nat → Nat → Bool) (leaf : (Nat → Nat) → Bool) :
    Nat → List (Nat × List Nat) → (Nat → Nat) → Bool
  | _, [], fixed => leaf fixed
  | 0, _ :: _, _ => false
  | fuel + 1, (i, domain) :: rest, fixed =>
    domain.all fun m =>
      let next := rest.map fun (j, opts) => (j, opts.filter fun other => pair i j m other)
      checkCompletions pair leaf fuel next (Function.update fixed i m)

private theorem checkCompletions_sound (d : Nat) (pair : Nat → Nat → Nat → Nat → Bool)
    (leaf : (Nat → Nat) → Bool) (actual : Nat → Nat)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b) :
    ∀ (fuel : Nat) (domains : List (Nat × List Nat)) (fixed : Nat → Nat),
      domains.length ≤ fuel →
      (domains.map Prod.fst).Nodup →
      (∀ row ∈ domains, actual row.1 ∈ row.2) →
      (∀ i ∈ domains.map Prod.fst, ∀ j ∈ domains.map Prod.fst, i ≠ j → pair i j (actual i) (actual j) = true) →
      (∀ i < d, i ∉ domains.map Prod.fst → fixed i = actual i) →
      checkCompletions pair leaf fuel domains fixed = true → leaf actual = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro domains fixed hLength _ _ _ hFixed hCheck
    have hEmpty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLength)
    subst domains
    rw [← leafExt fixed actual (fun i hi => hFixed i hi (by simp))]
    exact hCheck
  | succ fuel ih =>
    intro domains fixed hLength hDistinct hDomain hPair hFixed hCheck
    cases domains with
    | nil =>
      rw [checkCompletions] at hCheck
      rw [← leafExt fixed actual (fun i hi => hFixed i hi (by simp))]
      exact hCheck
    | cons row rest =>
      obtain ⟨i, opts⟩ := row
      let next := rest.map fun (j, options) => (j, options.filter fun other => pair i j (actual i) other)
      have hIndices : next.map Prod.fst = rest.map Prod.fst := by
        simp [next, List.map_map, Function.comp_def]
      have hNe : i ∉ rest.map Prod.fst := (List.nodup_cons.mp hDistinct).1
      have hCurrent := hDomain (i, opts) (by simp)
      rw [checkCompletions] at hCheck
      have hNext : checkCompletions pair leaf fuel next (Function.update fixed i (actual i)) = true :=
        List.all_eq_true.mp hCheck _ hCurrent
      apply ih next (Function.update fixed i (actual i)) _ _ _ _ _ hNext
      · simpa [next] using hLength
      · rw [hIndices]
        exact (List.nodup_cons.mp hDistinct).2
      · intro row hr
        obtain ⟨⟨j, options⟩, hj, rfl⟩ := List.mem_map.mp hr
        have hj' : j ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(j, options), hj, rfl⟩
        exact List.mem_filter.mpr ⟨hDomain (j, options) (by simp [hj]),
          hPair i (by simp) j (by simp [hj']) (fun he => hNe (he.symm ▸ hj'))⟩
      · rw [hIndices]
        exact fun j hj k hk hne => hPair j (by simp [hj]) k (by simp [hk]) hne
      · rw [hIndices]
        intro j hj hNot
        by_cases he : j = i
        · subst j
          simp
        · rw [Function.update_of_ne he]
          exact hFixed j hj (by simp [he, hNot])

private def domainsAtWidths (s d : Nat) (outside neighbors : Array Nat)
    (widths : List Nat) : List (Nat × List Nat) :=
  (List.range d).map fun i =>
    (i, (List.range (2^s)).filter fun m =>
      residualRootMaskCard s m == widths[i]?.getD 0 && residualRootRowCheck s d outside neighbors i m)

private theorem checkCompletions_mono (pair : Nat → Nat → Nat → Nat → Bool)
    {leaf₀ leaf₁ : (Nat → Nat) → Bool}
    (hLeaf : ∀ masks, leaf₀ masks = true → leaf₁ masks = true) (fuel : Nat)
    (domains : List (Nat × List Nat)) (fixed : Nat → Nat)
    (h : checkCompletions pair leaf₀ fuel domains fixed = true) :
    checkCompletions pair leaf₁ fuel domains fixed = true := by
  induction fuel generalizing domains fixed with
  | zero =>
    cases domains with
    | nil => exact hLeaf fixed h
    | cons row rest => simp [checkCompletions] at h
  | succ fuel ih =>
    cases domains with
    | nil => exact hLeaf fixed h
    | cons row rest =>
      obtain ⟨i, opts⟩ := row
      simp only [checkCompletions, List.all_eq_true] at h ⊢
      exact fun m hm => ih _ _ (h m hm)

def checkWidth (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (leaf : (Nat → Nat) → Bool) (widths : List Nat) : Bool :=
  checkCompletions (packedPair neighbors common touching) leaf d
    (domainsAtWidths s d outside neighbors widths) (fun _ => 0)

theorem checkWidth_mono (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths : List Nat) {leaf₀ leaf₁ : (Nat → Nat) → Bool}
    (hLeaf : ∀ masks, leaf₀ masks = true → leaf₁ masks = true)
    (h : checkWidth s d outside neighbors common touching leaf₀ widths = true) :
    checkWidth s d outside neighbors common touching leaf₁ widths = true :=
  checkCompletions_mono (packedPair neighbors common touching) hLeaf d _ _ h

theorem checkWidth_sound {s d : Nat} {outside neighbors : Array Nat} {budget common touching : Nat}
    {actual : Nat → Nat} {leaf : (Nat → Nat) → Bool}
    (model : ResidualRootCutModel s d outside neighbors budget actual)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b)
    (checked : checkWidth s d outside neighbors common touching leaf
      ((List.range d).map fun i => residualRootMaskCard s (actual i)) = true) : leaf actual = true := by
  let widths := (List.range d).map fun i => residualRootMaskCard s (actual i)
  let domains := domainsAtWidths s d outside neighbors widths
  have hIndices : domains.map Prod.fst = List.range d := by
    simp [domains, domainsAtWidths, List.map_map, Function.comp_def]
  apply checkCompletions_sound d (packedPair neighbors common touching) leaf actual leafExt d domains (fun _ => 0)
  · simp [domains, domainsAtWidths]
  · simpa only [hIndices] using List.nodup_range
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hId := List.mem_range.mp hi
    simp [List.mem_range, model.maskBound i hId, widths, List.getElem?_range hId, model.rowsOK i hId]
  · rw [hIndices]
    intro i hi j hj hne
    have hId := List.mem_range.mp hi
    have hJd := List.mem_range.mp hj
    rw [packedPair_eq tables (model.maskBound i hId) (model.maskBound j hJd)]
    exact model.pairsOK i j hId hJd hne
  · rw [hIndices]
    exact fun i hi ho => False.elim (ho (List.mem_range.mpr hi))
  · exact checked

def exactWidths (s d : Nat) (neighbors : Array Nat) (budget : Nat) : List (List Nat) :=
  (residualRootWidthCandidates s d neighbors budget).filter fun widths => widths.sum == budget

theorem checkWidths_sound {s d : Nat} {outside neighbors : Array Nat} {budget common touching : Nat}
    {actual : Nat → Nat} {leaf : (Nat → Nat) → Bool}
    (model : ResidualRootCutModel s d outside neighbors budget actual)
    (pairWidth : ResidualRootPairWidthBound s d neighbors actual)
    (exactCost : ((List.range d).map fun i => residualRootMaskCard s (actual i)).sum = budget)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (leafExt : ∀ a b : Nat → Nat, (∀ i < d, a i = b i) → leaf a = leaf b)
    (checked : ∀ widths ∈ exactWidths s d neighbors budget,
      checkWidth s d outside neighbors common touching leaf widths = true) : leaf actual = true :=
  checkWidth_sound model tables leafExt (checked _ (List.mem_filter.mpr
    ⟨residual_root_model_widths_mem model pairWidth, by simp [exactCost]⟩))

end Erdos151.Order67.TenResidueRooted

end

/- Order67RootMaskOrbit -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

abbrev RootMaskVertex (Old Outside : Type*) := Option (Old ⊕ Outside)

def rootMaskLabelEquiv (old outside : Nat) :
    Fin (old + outside + 1) ≃ RootMaskVertex (Fin old) (Fin outside) :=
  finSuccEquivLast.trans (Equiv.optionCongr finSumFinEquiv.symm)

def rootMaskCode {outside : Nat} (row : Finset (Fin outside)) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin outside => decide (j ∈ row))).toNat

@[simp] theorem rootMaskCode_testBit {outside : Nat} (row : Finset (Fin outside))
    (j : Fin outside) : (rootMaskCode row).testBit j.val = decide (j ∈ row) := by
  rw [rootMaskCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [j.isLt]

end Erdos151.Order67

end

/- Order67HighMaskCode -/

section

namespace Erdos151.Order67

open Finset

def maskFinset {n : Nat} (mask : Nat) : Finset (Fin n) :=
  univ.filter fun j => mask.testBit j.val

@[simp] theorem mem_maskFinset {n mask : Nat} {j : Fin n} :
    j ∈ maskFinset mask ↔ mask.testBit j.val = true := by
  simp [maskFinset]

@[simp] theorem maskFinset_rootMaskCode {n : Nat} (S : Finset (Fin n)) :
    maskFinset (rootMaskCode S) = S := by
  ext j
  simp

theorem rootMaskCode_bound {n : Nat} (S : Finset (Fin n)) : rootMaskCode S < 2 ^ n := by
  simpa [rootMaskCode] using
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).isLt

theorem rootMaskCode_testBit_of_le {n i : Nat} (S : Finset (Fin n)) (h : n ≤ i) :
    (rootMaskCode S).testBit i = false :=
  Nat.testBit_eq_false_of_lt ((rootMaskCode_bound S).trans_le (Nat.pow_le_pow_right (by decide) h))

theorem rootMaskCode_and_eq_zero {n : Nat} {S : Finset (Fin n)} {m : Nat}
    (h : Disjoint S (maskFinset m)) : rootMaskCode S &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    change (rootMaskCode S &&& m).testBit j.val = (0 : Nat).testBit j.val
    rw [Nat.testBit_and, rootMaskCode_testBit]
    by_cases hj : j ∈ S
    · have hm : m.testBit j.val = false := by
        simpa using (Finset.disjoint_left.mp h hj : j ∉ maskFinset m)
      simp [hj, hm]
    · simp [hj]
  · simp [Nat.testBit_and, rootMaskCode_testBit_of_le S (by omega : n ≤ i)]

end Erdos151.Order67

end

/- Order67TenResidueRootedLeafData -/

section

namespace Erdos151.Order67.TenResidueRooted

open Finset

abbrev Label (s d : Nat) := RootMaskVertex (Fin d) (Fin s)

def adj {s d : Nat} (outside neighbors : Array Nat) (masks : Nat → Nat) :
    Label s d → Label s d → Bool
  | none, some (.inl _) | some (.inl _), none => true
  | some (.inl i), some (.inl j) => residualRootAdj neighbors i.val j.val
  | some (.inr i), some (.inr j) => residualRootOutsideAdj outside i.val j.val
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) => (masks i.val).testBit j.val
  | _, _ => false

def labeledAdj (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat)
    (i j : Fin (d + s + 1)) : Bool :=
  adj outside neighbors masks (rootMaskLabelEquiv d s i) (rootMaskLabelEquiv d s j)

def endpointsSlow {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  let vertices := List.finRange n
  (vertices.filter fun i => vertices.any fun j =>
    edge i j && !(vertices.any fun k => edge k i && edge k j)).length

private def incoming {n : Nat} (edge : Fin n → Fin n → Bool) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun k => edge k i

def endpoints {n : Nat} (edge : Fin n → Fin n → Bool) : Nat :=
  let vertices := List.finRange n
  let masks := Array.ofFn fun i : Fin n => rootMaskCode (incoming edge i)
  (vertices.filter fun i => vertices.any fun j =>
    let iMask := masks[i.val]'(by simp [masks])
    let jMask := masks[j.val]'(by simp [masks])
    edge i j && ((iMask &&& jMask) == 0)).length

theorem endpoints_eq_slow {n : Nat} (edge : Fin n → Fin n → Bool) :
    endpoints edge = endpointsSlow edge := by
  have hNo (i j : Fin n) :
      (rootMaskCode (incoming edge i) &&& rootMaskCode (incoming edge j) == 0) =
        !((List.finRange n).any fun k => edge k i && edge k j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff]
    change _ ↔ ¬ ((List.finRange n).any fun k => edge k i && edge k j) = true
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro h ⟨k, hi, hj⟩
      have hbit := congrArg (fun m : Nat => m.testBit k.val) h
      simp [Nat.testBit_and, rootMaskCode_testBit, incoming, hi, hj] at hbit
    · intro h
      apply rootMaskCode_and_eq_zero
      rw [maskFinset_rootMaskCode]
      apply Finset.disjoint_left.mpr
      intro k hi hj
      exact h ⟨k, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  simp only [endpoints, endpointsSlow, Array.getElem_ofFn]
  simp only [hNo]

def hasIndependentQuartet {s d : Nat} (neighbors : Array Nat) (masks : Nat → Nat) : Bool :=
  decide (3 ≤ d ∧ 1 ≤ s) &&
    (!(residualRootAdj neighbors 0 1) && !(residualRootAdj neighbors 0 2) &&
      !(residualRootAdj neighbors 1 2)) &&
    (!((masks 0).testBit 0) && !((masks 1).testBit 0) && !((masks 2).testBit 0))

def leaf (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat) : Bool :=
  hasIndependentQuartet (s := s) (d := d) neighbors masks ||
    decide (endpoints (labeledAdj s d outside neighbors masks) ≤ 5)

private theorem adj_congr {s d : Nat} (outside neighbors : Array Nat)
    {a b : Nat → Nat} (h : ∀ i < d, a i = b i) (u v : Label s d) :
    adj outside neighbors a u v = adj outside neighbors b u v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => cases v <;> rfl
  | some u =>
    cases v with
    | none => cases u <;> rfl
    | some v =>
      cases u with
      | inl i => cases v with
        | inl j => rfl
        | inr j => simp [adj, h i.val i.isLt]
      | inr j => cases v with
        | inl i => simp [adj, h i.val i.isLt]
        | inr i => rfl

theorem leaf_congr (s d : Nat) (outside neighbors : Array Nat) (a b : Nat → Nat)
    (h : ∀ i < d, a i = b i) : leaf s d outside neighbors a = leaf s d outside neighbors b := by
  have hEdge : labeledAdj s d outside neighbors a = labeledAdj s d outside neighbors b := by
    funext i j
    exact adj_congr outside neighbors h ..
  unfold leaf
  rw [hEdge]
  by_cases hd : 3 ≤ d
  · simp [hasIndependentQuartet, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  · simp [hasIndependentQuartet, hd]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedCaseCheck -/

section

namespace Erdos151.Order67.TenResidueRooted

abbrev CheckedRootPair (s d countS countN : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN → ∀ {masks : Nat → Nat},
    let outside := rowsS[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    let budget := residualRootEdgeBudget s d outside neighbors 26
    ResidualRootCutModel s d outside neighbors budget masks →
      ResidualRootPairWidthBound s d neighbors masks →
      ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum = budget →
      leaf s d outside neighbors masks = true

def checkPair (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat) : Bool :=
  let budget := residualRootEdgeBudget s d outside neighbors 26
  (exactWidths s d neighbors budget).all
    (checkWidth s d outside neighbors common touching (leaf s d outside neighbors))

def inCatalogue (d : Nat) (catalogue : List (List Nat)) (masks : Nat → Nat) : Bool :=
  catalogue.contains ((List.range d).map masks)

def checkedLeaves (s d : Nat) (outside neighbors : Array Nat) (catalogue : List (List Nat)) : Bool :=
  catalogue.all fun row => leaf s d outside neighbors (fun i => row[i]?.getD 0)

theorem checkedLeaves_append (s d : Nat) (outside neighbors : Array Nat) (a b : List (List Nat)) :
    checkedLeaves s d outside neighbors (a ++ b) =
      (checkedLeaves s d outside neighbors a && checkedLeaves s d outside neighbors b) := by
  simp [checkedLeaves, List.all_append]

theorem checkWidth_of_catalogue (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths : List Nat) (catalogue : List (List Nat))
    (coverage : checkWidth s d outside neighbors common touching (inCatalogue d catalogue) widths = true)
    (checked : checkedLeaves s d outside neighbors catalogue = true) :
    checkWidth s d outside neighbors common touching (leaf s d outside neighbors) widths = true := by
  apply checkWidth_mono s d outside neighbors common touching widths _ coverage
  intro masks hm
  let row := (List.range d).map masks
  have hr : row ∈ catalogue := List.contains_iff_mem.mp hm
  have hEq : ∀ i < d, row[i]?.getD 0 = masks i := by
    intro i hi
    simp [row, List.getElem?_range hi]
  rw [← leaf_congr s d outside neighbors _ _ hEq]
  exact List.all_eq_true.mp checked row hr

theorem checkPair_sound {s d : Nat} {outside neighbors : Array Nat} {common touching : Nat}
    {masks : Nat → Nat}
    (model : ResidualRootCutModel s d outside neighbors (residualRootEdgeBudget s d outside neighbors 26) masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (exactCost : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum =
      residualRootEdgeBudget s d outside neighbors 26)
    (tables : ResidualRootPackedTablesValid s outside common touching)
    (checked : checkPair s d outside neighbors common touching = true) :
    leaf s d outside neighbors masks = true :=
  checkWidths_sound model pairWidth exactCost tables (leaf_congr s d outside neighbors)
    (List.all_eq_true.mp checked)

end Erdos151.Order67.TenResidueRooted

end

/- Order67TriangleFreeAtlasEightLevel3 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel3Rows : Array (Array Nat) := #[
#[0,0,0],
#[0,4,2],
#[4,4,3]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel8 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel8Rows : Array (Array Nat) := #[
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[12,48,81,161,134,74,164,88],
#[],
#[],
#[],
#[14,49,81,161,134,74,164,88],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[18,33,72,132,193,194,52,56],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[]
]

end Erdos151.Order67

end

/- Order67TenResidueRootedNumericDegreeThree -/

section

namespace Erdos151.Order67.TenResidueRooted

def allAtlasThree : List Nat := [0, 1, 2]

private abbrev packedCommon211 : Nat := 6277101735386703152033556252591221224735761190757565006647

private abbrev packedTouching211 : Nat := 113379904754063446484605396734027438853412806599109687270709542313524694351872

private abbrev packedCommon215 : Nat := 6277101735386703152033556252591221224735761190757565006655

private abbrev packedTouching215 : Nat := 106142899176731184270239891312522777064822428070624114213270585184786636079104

private abbrev packedCommon243 : Nat := 1461524025528669747587240850275508379479124939039

private abbrev packedTouching243 : Nat := 108047409337361090734318084105256749856096934184878864583656989250711980081152

private def TenResidueRootedNumericDegreeThree_checkOutside (i : Nat) (j : Fin 3) (common touching : Nat) : Bool :=
  checkPair 8 3 (atlasLevel8Rows[i]?.getD #[]) (atlasLevel3Rows[j.val]?.getD #[]) common touching

private def TenResidueRootedNumericDegreeThree_checkAt (i : Nat) (j : Fin 3) (common touching : Nat) (widths : List Nat) : Bool :=
  let outside := atlasLevel8Rows[i]?.getD #[]
  let neighbors := atlasLevel3Rows[j.val]?.getD #[]
  checkWidth 8 3 outside neighbors common touching (leaf 8 3 outside neighbors) widths

private theorem TenResidueRootedNumericDegreeThree_checkOutside_of_profiles (i : Nat) (j : Fin 3) (common touching : Nat)
    (profiles : List (List Nat))
    (hProfiles : exactWidths 8 3 (atlasLevel3Rows[j.val]?.getD #[])
      (residualRootEdgeBudget 8 3 (atlasLevel8Rows[i]?.getD #[]) (atlasLevel3Rows[j.val]?.getD #[]) 26) = profiles)
    (hCheck : profiles.all (TenResidueRootedNumericDegreeThree_checkAt i j common touching) = true) : TenResidueRootedNumericDegreeThree_checkOutside i j common touching = true := by
  unfold TenResidueRootedNumericDegreeThree_checkOutside checkPair
  dsimp only
  rw [hProfiles]
  exact hCheck

theorem check211 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → TenResidueRootedNumericDegreeThree_checkOutside 211 j packedCommon211 packedTouching211 = true := by
  decide +kernel

private def block215_1_0_0 : List (List Nat) :=
  [[27, 64, 64],
   [39, 128, 128],
   [86, 8, 8],
   [105, 16, 16],
   [149, 32, 32],
   [170, 4, 4],
   [204, 2, 2],
   [240, 1, 1]]

private theorem leaves215_1_0_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[1]?.getD #[]) block215_1_0_0 = true := by
  decide +kernel

private def catalogue215_1_0 : List (List Nat) :=
  block215_1_0_0

private theorem coverage215_1_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[1]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_1_0) [4, 1, 1] = true := by
  decide +kernel

private theorem width215_1_0 :
    TenResidueRootedNumericDegreeThree_checkAt 215 1 packedCommon215 packedTouching215 [4, 1, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_1_0 coverage215_1_0
  simp only [catalogue215_1_0, leaves215_1_0_0]

private def block215_2_0_0 : List (List Nat) :=
  [[1, 240, 0],
   [2, 204, 0],
   [4, 170, 0],
   [8, 86, 0],
   [16, 105, 0],
   [32, 149, 0],
   [64, 27, 0],
   [128, 39, 0]]

private theorem leaves215_2_0_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_0_0 = true := by
  decide +kernel

private def catalogue215_2_0 : List (List Nat) :=
  block215_2_0_0

private theorem coverage215_2_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_0) [1, 4, 0] = true := by
  decide +kernel

private theorem width215_2_0 :
    TenResidueRootedNumericDegreeThree_checkAt 215 2 packedCommon215 packedTouching215 [1, 4, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_0 coverage215_2_0
  simp only [catalogue215_2_0, leaves215_2_0_0]

private def block215_2_1_0 : List (List Nat) :=
  [[5, 162, 0],
   [5, 176, 0],
   [6, 168, 0],
   [6, 200, 0],
   [9, 82, 0],
   [9, 112, 0],
   [10, 84, 0],
   [10, 196, 0]]

private theorem leaves215_2_1_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_0 = true := by
  decide +kernel

private def block215_2_1_1 : List (List Nat) :=
  [[12, 82, 0],
   [12, 162, 0],
   [12, 194, 0],
   [17, 104, 0],
   [17, 224, 0],
   [18, 73, 0],
   [18, 76, 0],
   [24, 67, 0]]

private theorem leaves215_2_1_1 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_1 = true := by
  decide +kernel

private def block215_2_1_2 : List (List Nat) :=
  [[24, 70, 0],
   [24, 97, 0],
   [33, 148, 0],
   [33, 208, 0],
   [34, 133, 0],
   [34, 140, 0],
   [36, 131, 0],
   [36, 138, 0]]

private theorem leaves215_2_1_2 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_2 = true := by
  decide +kernel

private def block215_2_1_3 : List (List Nat) :=
  [[36, 145, 0],
   [48, 73, 0],
   [48, 133, 0],
   [48, 193, 0],
   [65, 26, 0],
   [65, 56, 0],
   [65, 176, 0],
   [66, 25, 0]]

private theorem leaves215_2_1_3 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_3 = true := by
  decide +kernel

private def block215_2_1_4 : List (List Nat) :=
  [[66, 28, 0],
   [66, 140, 0],
   [68, 26, 0],
   [68, 138, 0],
   [72, 19, 0],
   [72, 22, 0],
   [80, 11, 0],
   [80, 41, 0]]

private theorem leaves215_2_1_4 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_4 = true := by
  decide +kernel

private def block215_2_1_5 : List (List Nat) :=
  [[96, 25, 0],
   [96, 145, 0],
   [129, 38, 0],
   [129, 52, 0],
   [129, 112, 0],
   [130, 37, 0],
   [130, 44, 0],
   [130, 76, 0]]

private theorem leaves215_2_1_5 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_5 = true := by
  decide +kernel

private def block215_2_1_6 : List (List Nat) :=
  [[132, 35, 0],
   [132, 42, 0],
   [136, 38, 0],
   [136, 70, 0],
   [144, 37, 0],
   [144, 97, 0],
   [160, 7, 0],
   [160, 21, 0]]

private theorem leaves215_2_1_6 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_6 = true := by
  decide +kernel

private def catalogue215_2_1 : List (List Nat) :=
  block215_2_1_0 ++ block215_2_1_1 ++ block215_2_1_2 ++ block215_2_1_3 ++ block215_2_1_4 ++ block215_2_1_5 ++ block215_2_1_6

private theorem coverage215_2_1 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_1) [2, 3, 0] = true := by
  decide +kernel

private theorem width215_2_1 :
    TenResidueRootedNumericDegreeThree_checkAt 215 2 packedCommon215 packedTouching215 [2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_1 coverage215_2_1
  simp only [catalogue215_2_1, checkedLeaves_append, Bool.and_true, leaves215_2_1_0, leaves215_2_1_1, leaves215_2_1_2, leaves215_2_1_3, leaves215_2_1_4, leaves215_2_1_5, leaves215_2_1_6]

private def block215_2_2_0 : List (List Nat) :=
  [[7, 160, 0],
   [11, 80, 0],
   [19, 72, 0],
   [21, 160, 0],
   [22, 72, 0],
   [25, 66, 0],
   [25, 96, 0],
   [26, 65, 0]]

private theorem leaves215_2_2_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_0 = true := by
  decide +kernel

private def block215_2_2_1 : List (List Nat) :=
  [[26, 68, 0],
   [28, 66, 0],
   [35, 132, 0],
   [37, 130, 0],
   [37, 144, 0],
   [38, 129, 0],
   [38, 136, 0],
   [41, 80, 0]]

private theorem leaves215_2_2_1 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_1 = true := by
  decide +kernel

private def block215_2_2_2 : List (List Nat) :=
  [[42, 132, 0],
   [44, 130, 0],
   [52, 129, 0],
   [56, 65, 0],
   [67, 24, 0],
   [70, 24, 0],
   [70, 136, 0],
   [73, 18, 0]]

private theorem leaves215_2_2_2 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_2 = true := by
  decide +kernel

private def block215_2_2_3 : List (List Nat) :=
  [[73, 48, 0],
   [76, 18, 0],
   [76, 130, 0],
   [82, 9, 0],
   [82, 12, 0],
   [84, 10, 0],
   [97, 24, 0],
   [97, 144, 0]]

private theorem leaves215_2_2_3 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_3 = true := by
  decide +kernel

private def block215_2_2_4 : List (List Nat) :=
  [[104, 17, 0],
   [112, 9, 0],
   [112, 129, 0],
   [131, 36, 0],
   [133, 34, 0],
   [133, 48, 0],
   [138, 36, 0],
   [138, 68, 0]]

private theorem leaves215_2_2_4 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_4 = true := by
  decide +kernel

private def block215_2_2_5 : List (List Nat) :=
  [[140, 34, 0],
   [140, 66, 0],
   [145, 36, 0],
   [145, 96, 0],
   [148, 33, 0],
   [162, 5, 0],
   [162, 12, 0],
   [168, 6, 0]]

private theorem leaves215_2_2_5 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_5 = true := by
  decide +kernel

private def block215_2_2_6 : List (List Nat) :=
  [[176, 5, 0],
   [176, 65, 0],
   [193, 48, 0],
   [194, 12, 0],
   [196, 10, 0],
   [200, 6, 0],
   [208, 33, 0],
   [224, 17, 0]]

private theorem leaves215_2_2_6 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_6 = true := by
  decide +kernel

private def catalogue215_2_2 : List (List Nat) :=
  block215_2_2_0 ++ block215_2_2_1 ++ block215_2_2_2 ++ block215_2_2_3 ++ block215_2_2_4 ++ block215_2_2_5 ++ block215_2_2_6

private theorem coverage215_2_2 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_2) [3, 2, 0] = true := by
  decide +kernel

private theorem width215_2_2 :
    TenResidueRootedNumericDegreeThree_checkAt 215 2 packedCommon215 packedTouching215 [3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_2 coverage215_2_2
  simp only [catalogue215_2_2, checkedLeaves_append, Bool.and_true, leaves215_2_2_0, leaves215_2_2_1, leaves215_2_2_2, leaves215_2_2_3, leaves215_2_2_4, leaves215_2_2_5, leaves215_2_2_6]

private def block215_2_3_0 : List (List Nat) :=
  [[27, 64, 0],
   [39, 128, 0],
   [86, 8, 0],
   [105, 16, 0],
   [149, 32, 0],
   [170, 4, 0],
   [204, 2, 0],
   [240, 1, 0]]

private theorem leaves215_2_3_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_3_0 = true := by
  decide +kernel

private def catalogue215_2_3 : List (List Nat) :=
  block215_2_3_0

private theorem coverage215_2_3 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_3) [4, 1, 0] = true := by
  decide +kernel

private theorem width215_2_3 :
    TenResidueRootedNumericDegreeThree_checkAt 215 2 packedCommon215 packedTouching215 [4, 1, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_3 coverage215_2_3
  simp only [catalogue215_2_3, leaves215_2_3_0]

theorem check215 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → TenResidueRootedNumericDegreeThree_checkOutside 215 j packedCommon215 packedTouching215 = true := by
  intro j hj
  fin_cases j
  · decide +kernel
  · apply TenResidueRootedNumericDegreeThree_checkOutside_of_profiles _ _ _ _ [[4, 1, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width215_1_0
  · apply TenResidueRootedNumericDegreeThree_checkOutside_of_profiles _ _ _ _ [[1, 4, 0], [2, 3, 0], [3, 2, 0], [4, 1, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width215_2_0, width215_2_1, width215_2_2, width215_2_3⟩

theorem check243 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → TenResidueRootedNumericDegreeThree_checkOutside 243 j packedCommon243 packedTouching243 = true := by
  decide +kernel

end Erdos151.Order67.TenResidueRooted

end

/- Order67ResidualDensity -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def RamseyThreeFourOnNine : Prop :=
  ∀ J : SimpleGraph (Fin 9), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree 4

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem clique_card_le {k : ℕ} {A : Set (Fin n)} {S : Finset (Fin n)}
    (hG : G.CliqueFreeOn A (k + 1)) (hS : G.IsClique (S : Set (Fin n)))
    (hsubset : (S : Set (Fin n)) ⊆ A) : S.card ≤ k := by
  by_contra! h
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  exact hG ((coe_subset.mpr hTS).trans hsubset) ⟨hS.subset hTS, hT⟩

theorem ramseyThreeFourOnNine : RamseyThreeFourOnNine := by
  intro J hJ hJc
  classical
  have hmax (v : Fin 9) : J.degree v ≤ 3 := by
    rw [← J.card_neighborFinset_eq_degree]
    apply clique_card_le hJc.cliqueFreeOn ?_ (Set.subset_univ _)
    simpa using J.isIndepSet_neighborSet_of_triangleFree hJ v
  have hdegree (v : Fin 9) : J.degree v = 3 := by
    let S := Jᶜ.neighborFinset v
    have hWithin : Jᶜ.CliqueFreeOn (S : Set (Fin 9)) 3 := by
      intro T hTS hT
      exact hJc _ (hT.insert (a := v) (fun w hw => (Jᶜ.mem_neighborFinset _ _).mp (hTS hw)))
    have hSsmall : S.card ≤ 5 := by
      by_contra! hbig
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < S.card by omega)
      let A := J.neighborFinset w ∩ S
      let B := Jᶜ.neighborFinset w ∩ S
      have hA : A.card ≤ 2 := by
        apply clique_card_le hWithin ?_ (coe_subset.mpr inter_subset_right)
        rw [isClique_compl]
        intro x hx y hy hne
        exact (J.isIndepSet_neighborSet_of_triangleFree hJ w)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
          ((J.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) hne
      have hB : B.card ≤ 2 := by
        apply clique_card_le hJ.cliqueFreeOn ?_ (Set.subset_univ _)
        intro x hx y hy hxy
        obtain ⟨hwx, hxS⟩ := mem_inter.mp hx
        obtain ⟨hwy, hyS⟩ := mem_inter.mp hy
        by_contra hnot
        have htri : Jᶜ.IsNClique 3 ({w, x, y} : Finset (Fin 9)) :=
          is3Clique_iff.mpr ⟨w, x, y, (Jᶜ.mem_neighborFinset _ _).mp hwx,
            (Jᶜ.mem_neighborFinset _ _).mp hwy, (J.compl_adj _ _).mpr ⟨hxy, hnot⟩, rfl⟩
        apply hWithin ?_ htri
        intro z hz
        change z ∈ ({w, x, y} : Finset (Fin 9)) at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcover : S ⊆ insert w (A ∪ B) := by
        intro x hx
        by_cases heq : x = w
        · subst x
          exact mem_insert_self _ _
        apply mem_insert_of_mem
        by_cases hadj : J.Adj w x
        · exact mem_union_left _ (mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr hadj, hx⟩)
        · exact mem_union_right _ (mem_inter.mpr
            ⟨(Jᶜ.mem_neighborFinset _ _).mpr ((J.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hx⟩)
      have hcard := card_mono hcover
      have hins := card_insert_le w (A ∪ B)
      have hun := card_union_le A B
      omega
    change (Jᶜ.neighborFinset v).card ≤ 5 at hSsmall
    rw [Jᶜ.card_neighborFinset_eq_degree, J.degree_compl, Fintype.card_fin] at hSsmall
    have := hmax v
    omega
  have hsum := J.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

omit [DecidableRel G.Adj] in
theorem card_le_eight_of_triangle_free_on (hRamsey : RamseyThreeFourOnNine)
    (hGc : Gᶜ.CliqueFree 4) {W : Finset (Fin n)}
    (hW : G.CliqueFreeOn (W : Set (Fin n)) 3) : W.card ≤ 8 := by
  by_contra! hcard
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq
    (show 9 ≤ W.card by omega)
  let f₀ : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hScard)
  let f : Fin 9 ↪ Fin n := f₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hW ?_ hTG
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact hS (f₀.symm i).property
  have hcomp : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.eq_iff]
  apply hRamsey (G.comap f) hJ
  rw [hcomp]
  exact hGc.comap (SimpleGraph.Embedding.comap f Gᶜ).isContained

private theorem degree_le_eight (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : G.degree v ≤ 8 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_eight_of_triangle_free_on hRamsey hGc
  intro T hT hclique
  exact hG _ (hclique.insert (a := v) (fun w hw => (G.mem_neighborFinset v w).mp (hT hw)))

private theorem order_le_degree_add_nine (hRamsey : RamseyThreeFourOnNine)
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) : n ≤ G.degree v + 9 := by
  have hd := degree_le_eight (G := Gᶜ) hRamsey hGc (by simpa only [compl_compl] using hG) v
  rw [G.degree_compl v, Fintype.card_fin] at hd
  omega

theorem residual_degree_at_least_order_sub_nine (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) : n - 9 ≤ G.degree v := by
  have h := order_le_degree_add_nine ramseyThreeFourOnNine hG hGc v
  omega

end Erdos151.Order67

end

/- Order67BareEdges -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

end Erdos151.Order67

end

/- Order67TenAnchorResidueBudget -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem induced_degree_eq_card_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (x : R) :
    (G.induce (R : Set V)).degree x = (R.filter (G.Adj x.val)).card := by
  classical
  let B := G.induce (R : Set V)
  have hMap : (B.neighborFinset x).map (Function.Embedding.subtype (fun y => y ∈ R)) = R.filter (G.Adj x.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨a.property, (B.mem_neighborFinset _ _).mp ha⟩
    · intro hy
      obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y, hyR⟩, (B.mem_neighborFinset _ _).mpr hxy, rfl⟩
  change B.degree x = _
  rw [← B.card_neighborFinset_eq_degree, ← hMap, card_map]

open Classical in
theorem residue_internal_degree_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) :
    (∑ x ∈ R, (R.filter (G.Adj x)).card) = 2 * (G.induce (R : Set V)).edgeFinset.card := by
  classical
  let B := G.induce (R : Set V)
  calc
    _ = ∑ x : R, (R.filter (G.Adj x.val)).card := (Finset.sum_coe_sort R _).symm
    _ = ∑ x : R, B.degree x := sum_congr rfl fun x _ => (induced_degree_eq_card_filter G R x).symm
    _ = _ := B.sum_degrees_eq_twice_card_edges

open Classical in
theorem sum_induced_cross_contacts_comm {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I R : Finset V) :
    (∑ x ∈ R, (I.filter (G.Adj x)).card) = ∑ a ∈ I, (R.filter (G.Adj a)).card := by
  classical
  have hCount (S : Finset V) (x : V) : (S.filter (G.Adj x)).card =
      ∑ a ∈ S, if G.Adj x a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hCount]
  rw [sum_comm]
  simp only [G.adj_comm]

open Classical in
theorem residue_induced_edge_partition {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R T : Finset V} (hT : T ⊆ R) :
    let S := R \ T
    (G.induce (R : Set V)).edgeFinset.card =
      (G.induce (T : Set V)).edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card +
      ∑ x ∈ S, (T.filter (G.Adj x)).card := by
  classical
  let S := R \ T
  have hJoin : T ∪ S = R := union_sdiff_of_subset hT
  have hDis : Disjoint T S := Finset.disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp hs).2 ht
  have hRow (x : V) : (R.filter (G.Adj x)).card = (T.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    rw [← hJoin, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hSplit (f : V → Nat) : (∑ x ∈ R, f x) = (∑ x ∈ T, f x) + ∑ x ∈ S, f x := by
    rw [← hJoin, sum_union hDis]
  have hCount := residue_internal_degree_sum G R
  rw [hSplit] at hCount
  simp_rw [hRow] at hCount
  rw [sum_add_distrib, sum_add_distrib, residue_internal_degree_sum G T, residue_internal_degree_sum G S,
    sum_induced_cross_contacts_comm S T] at hCount
  change (G.induce (R : Set V)).edgeFinset.card =
    (G.induce (T : Set V)).edgeFinset.card + (G.induce (S : Set V)).edgeFinset.card +
    ∑ x ∈ S, (T.filter (G.Adj x)).card
  omega

end Erdos151.Order67

end

/- Order67ResidualRootBudget -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem nonneighbors_eq_sdiff (v : V) :
    univ \ insert v (G.neighborFinset v) = Gᶜ.neighborFinset v := by
  ext x
  simp [compl_adj, ne_comm, not_or]

private theorem root_side_disjoint (v : V) : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) :=
  Finset.disjoint_left.mpr fun x hx hs =>
    ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hs)).2 ((G.mem_neighborFinset v x).mp hx)

theorem residual_root_neighbor_degree (v x : V) (hx : G.Adj v x) :
    G.degree x = 1 + ((G.neighborFinset v).filter (G.Adj x)).card +
      ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hNeigh : G.neighborFinset x = insert v ((N.filter (G.Adj x)) ∪ (S.filter (G.Adj x))) := by
    ext y
    by_cases hy : y = v
    · subst y
      simp [G.adj_symm hx]
    · have hSide : G.Adj v y ∨ (¬ G.Adj v y ∧ v ≠ y) := by
        by_cases h : G.Adj v y
        · exact Or.inl h
        · exact Or.inr ⟨h, Ne.symm hy⟩
      simp only [mem_insert, mem_union, mem_filter, N, S, mem_neighborFinset, compl_adj, hy, false_or]
      tauto
  have hRoot : v ∉ N.filter (G.Adj x) ∪ S.filter (G.Adj x) := by simp [N, S]
  have hDis := (root_side_disjoint G v).mono (filter_subset (G.Adj x) N) (filter_subset (G.Adj x) S)
  rw [← G.card_neighborFinset_eq_degree, hNeigh, card_insert_of_notMem hRoot, card_union_of_disjoint hDis]
  simp [N, S, Nat.add_comm, Nat.add_left_comm]

theorem residual_root_edge_partition (v : V) :
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    G.edgeFinset.card =
      G.degree v + (G.induce (N : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let R := insert v N
  have hAll := residue_induced_edge_partition (G := G) (R := univ) (T := R) (subset_univ _)
  dsimp only at hAll
  let f : (G.induce ((univ : Finset V) : Set V)) ≃g G :=
    ⟨⟨Subtype.val, fun x => ⟨x, mem_univ x⟩, fun x => Subtype.eta _ _, fun _ => rfl⟩, Iff.rfl⟩
  have hUniv := f.card_edgeFinset_eq
  have hS : univ \ R = S := nonneighbors_eq_sdiff G v
  rw [hUniv, hS] at hAll
  have hFilter (x : V) (hx : x ∈ S) : R.filter (G.Adj x) = N.filter (G.Adj x) := by
    have hvx := ((G.compl_adj v x).mp ((Gᶜ.mem_neighborFinset v x).mp hx)).2
    have hxv : ¬ G.Adj x v := fun h => hvx (G.adj_symm h)
    simp [R, filter_insert, hxv]
  have hCross : (∑ x ∈ S, (R.filter (G.Adj x)).card) = ∑ x ∈ N, (S.filter (G.Adj x)).card :=
    (sum_congr rfl fun x hx => congrArg card (hFilter x hx)).trans
      (sum_induced_cross_contacts_comm (G := G) N S)
  rw [hCross] at hAll
  have hRoot := residue_induced_edge_partition (G := G) (R := R) (T := N) (subset_insert _ _)
  dsimp only at hRoot
  have hvN : v ∉ N := by simp [N]
  have hDiff : R \ N = {v} := by ext x; by_cases hx : x = v <;> simp [R, hx, hvN]
  rw [hDiff, sum_singleton] at hRoot
  have hOne : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    have h := (G.induce (({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
    simpa using h
  have hDeg : (N.filter (G.Adj v)).card = G.degree v := by
    rw [filter_eq_self.mpr (fun x hx => (G.mem_neighborFinset v x).mp hx)]
    exact G.card_neighborFinset_eq_degree v
  rw [hOne, hDeg] at hRoot
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set V)).edgeFinset.card +
    (G.induce (S : Set V)).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card
  rw [hRoot] at hAll
  omega

end Erdos151.Order67

end

/- Order67ResidualDensityTwelveThree -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_common_nonadjacent_misses_le_three {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) :
    ((univ.erase x |>.erase y).filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)).card ≤ 3 := by
  let S := (univ.erase x |>.erase y).filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hS : G.IsClique (S : Set (Fin n)) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hax : a ≠ x := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp ha).1)).1
    have hay : a ≠ y := (mem_erase.mp (mem_filter.mp ha).1).1
    have hbx : b ≠ x := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hb).1)).1
    have hby : b ≠ y := (mem_erase.mp (mem_filter.mp hb).1).1
    by_contra hn
    have ht : Gᶜ.IsNClique 3 ({x, y, a} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨x, y, a, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
        (G.compl_adj _ _).mpr ⟨hax.symm, ha'.1⟩,
        (G.compl_adj _ _).mpr ⟨hay.symm, ha'.2⟩, rfl⟩
    apply hGc _ (ht.insert (a := b) ?_)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (G.compl_adj _ _).mpr ⟨hbx, fun h => hb'.1 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨hby, fun h => hb'.2 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨hab.symm, fun h => hn h.symm⟩
  by_contra! h
  change 3 < S.card at h
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hfree : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
  exact hfree (Set.subset_univ _) ⟨hS.subset hTS, hTcard⟩

open Classical in
theorem residual_nonadjacent_pair_crossing_general {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) (S : Finset (Fin n))
    (hx : x ∉ S) (hy : y ∉ S) :
    S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card + 3 := by
  let A := S.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  let M := S.filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hm : M.card ≤ 3 := by
    have hs : M ⊆ (univ.erase x |>.erase y).filter
        (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z) := by
      intro z hz
      obtain ⟨hzS, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hy (h ▸ hzS),
        mem_erase.mpr ⟨fun h => hx (h ▸ hzS), mem_univ _⟩⟩, hz'⟩
    exact (card_mono hs).trans (residual_common_nonadjacent_misses_le_three hG hGc hxy hxy')
  have hcover : S ⊆ (A ∪ B) ∪ M := by
    intro z hz
    by_cases hzx : G.Adj x z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, hzx⟩))
    by_cases hzy : G.Adj y z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz, hzy⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, hzx, hzy⟩)
  have h1 := card_mono hcover
  have h2 := card_union_le (A ∪ B) M
  have h3 := card_union_le A B
  change S.card ≤ A.card + B.card + 3
  omega

end Erdos151.Order67

end

/- Order67ResidualDensityTwelveFourPhysicalLemmas -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_cut_adjacent_pair_common_independent {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {x y : Fin n} (hxy : G.Adj x y) (S : Finset (Fin n)) :
    G.IsIndepSet ((S.filter (fun z => G.Adj x z ∧ G.Adj y z) : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  intro hAdj
  have ht : G.IsNClique 3 ({y, a, b} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨y, a, b, ha'.2, hb'.2, hAdj, rfl⟩
  apply hG _ (ht.insert (a := x) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxy
  · exact ha'.1
  · exact hb'.1

open Classical in
theorem residual_cut_nonadjacent_pair_common_misses_clique {n : Nat} {G : SimpleGraph (Fin n)}
    (hGc : Gᶜ.CliqueFree 4) {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y)
    (S : Finset (Fin n)) (hx : x ∉ S) (hy : y ∉ S) :
    G.IsClique ((S.filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z) : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb hab
  have haS := (mem_filter.mp ha).1
  have hbS := (mem_filter.mp hb).1
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hax : a ≠ x := fun he => hx (he ▸ haS)
  have hay : a ≠ y := fun he => hy (he ▸ haS)
  have hbx : b ≠ x := fun he => hx (he ▸ hbS)
  have hby : b ≠ y := fun he => hy (he ▸ hbS)
  by_contra hn
  have ht : Gᶜ.IsNClique 3 ({x, y, a} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨x, y, a, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
      (G.compl_adj _ _).mpr ⟨hax.symm, ha'.1⟩,
      (G.compl_adj _ _).mpr ⟨hay.symm, ha'.2⟩, rfl⟩
  apply hGc _ (ht.insert (a := b) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact (G.compl_adj _ _).mpr ⟨hbx, fun h => hb'.1 h.symm⟩
  · exact (G.compl_adj _ _).mpr ⟨hby, fun h => hb'.2 h.symm⟩
  · exact (G.compl_adj _ _).mpr ⟨hab.symm, fun h => hn h.symm⟩

end Erdos151.Order67

end

/- Order67ResidualDensityTwelveFourRootSemantics -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_range_filter_card (d : Nat) (p : Nat → Bool) :
    ((List.range d).filter p).length = (univ.filter (fun i : Fin d => p i.val)).card := by
  let L := (List.range d).filter p
  have hnodup : L.Nodup := List.Nodup.filter p List.nodup_range
  have hset : L.toFinset = (univ.filter (fun i : Fin d => p i.val)).image Fin.val := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, mem_image, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x,hx⟩, hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
  have hc := List.toFinset_card_of_nodup hnodup
  rw [hset, card_image_of_injective _ Fin.val_injective] at hc
  exact hc.symm

theorem residual_range_sum (d : Nat) (f : Nat → Nat) :
    ((List.range d).map f).sum = ∑ i : Fin d, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem residual_root_mask_code_card {s : Nat} (M : Finset (Fin s)) :
    residualRootMaskCard s (rootMaskCode M) = M.card := by
  rw [residualRootMaskCard, residual_range_filter_card]
  congr 1
  ext i
  simp [rootMaskCode_testBit]

open Classical in
theorem residual_root_neighbor_degree_count {d : Nat} (rows : Array Nat) (i : Fin d) :
    residualRootNeighborDegree d rows i.val = (atlasGraphOfRows rows).degree i := by
  rw [residualRootNeighborDegree, residual_range_filter_card,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp [residualRootAdj_iff]

theorem residual_root_pairs_membership (n a b : Nat) :
    (a,b) ∈ residualRootPairs n ↔ a < n ∧ b < n ∧ a < b := by
  simp [residualRootPairs, List.mem_flatMap, List.mem_filterMap]

theorem residual_root_triples_membership (n a b c : Nat) :
    (a,b,c) ∈ residualRootTriples n ↔ a < n ∧ b < n ∧ c < n ∧ a < b ∧ b < c := by
  simp [residualRootTriples, List.mem_flatMap, List.mem_filterMap,
    residual_root_pairs_membership, and_assoc, and_left_comm, and_comm]

theorem residual_root_outside_adj_iff {s : Nat} (rows : Array Nat) (i j : Fin s) :
    residualRootOutsideAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows)ᶜ.Adj i j := by
  have h := residualRootAdj_iff rows i j
  cases hval : residualRootAdj rows i.val j.val <;>
    simp [residualRootOutsideAdj, hval, SimpleGraph.compl_adj, Fin.ext_iff] at * <;> tauto

theorem residual_root_outside_triangles_membership (s : Nat) (rows : Array Nat) (a b c : Nat) :
    (a,b,c) ∈ residualRootOutsideTriangles s rows ↔
      a < s ∧ b < s ∧ c < s ∧ a < b ∧ b < c ∧
      residualRootOutsideAdj rows a b = true ∧ residualRootOutsideAdj rows a c = true ∧
      residualRootOutsideAdj rows b c = true := by
  simp [residualRootOutsideTriangles, residual_root_triples_membership,
    and_assoc, and_left_comm, and_comm]

open Classical in
theorem residual_root_triangle_mask_check {s : Nat} (rows : Array Nat) (M : Finset (Fin s))
    (hfree : (atlasGraphOfRows rows)ᶜ.CliqueFreeOn (M : Set (Fin s)) 3) :
    (residualRootOutsideTriangles s rows).all (fun (a,b,c) =>
      !((rootMaskCode M).testBit a && (rootMaskCode M).testBit b &&
        (rootMaskCode M).testBit c)) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b,c⟩ ht
  obtain ⟨ha,hb,hc,hab,hbc,heab,heac,hebc⟩ :=
    (residual_root_outside_triangles_membership s rows a b c).mp ht
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  let C : Fin s := ⟨c,hc⟩
  have hbitA : (rootMaskCode M).testBit a = decide (A ∈ M) := rootMaskCode_testBit M A
  have hbitB : (rootMaskCode M).testBit b = decide (B ∈ M) := rootMaskCode_testBit M B
  have hbitC : (rootMaskCode M).testBit c = decide (C ∈ M) := rootMaskCode_testBit M C
  dsimp only
  rw [hbitA,hbitB,hbitC]
  by_cases hA : A ∈ M <;> by_cases hB : B ∈ M <;> by_cases hC : C ∈ M <;>
    simp [hA,hB,hC]
  exfalso
  have hab' : (atlasGraphOfRows rows)ᶜ.Adj A B := (residual_root_outside_adj_iff rows A B).mp heab
  have hac' : (atlasGraphOfRows rows)ᶜ.Adj A C := (residual_root_outside_adj_iff rows A C).mp heac
  have hbc' : (atlasGraphOfRows rows)ᶜ.Adj B C := (residual_root_outside_adj_iff rows B C).mp hebc
  have ht' : (atlasGraphOfRows rows)ᶜ.IsNClique 3 ({A,B,C} : Finset (Fin s)) :=
    is3Clique_iff.mpr ⟨A,B,C,hab',hac',hbc',rfl⟩
  apply hfree ?_ ht'
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

open Classical in
theorem residual_root_intersection_mask_check {s : Nat} (rows : Array Nat)
    (M N : Finset (Fin s))
    (hind : (atlasGraphOfRows rows)ᶜ.IsIndepSet ((M ∩ N : Finset (Fin s)) : Set (Fin s))) :
    residualRootIntersectionCheck s rows (rootMaskCode M &&& rootMaskCode N) = true := by
  unfold residualRootIntersectionCheck
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hp
  obtain ⟨hp, hab⟩ := List.mem_filter.mp hp
  obtain ⟨ha,hb,hlt⟩ := (residual_root_pairs_membership s a b).mp hp
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  have hne : A ≠ B := by intro h; have he := congrArg Fin.val h; change a = b at he; omega
  have hadj : (atlasGraphOfRows rows)ᶜ.Adj A B := (residual_root_outside_adj_iff rows A B).mp hab
  dsimp only
  rw [Nat.testBit_and, Nat.testBit_and, rootMaskCode_testBit M A, rootMaskCode_testBit N A,
    rootMaskCode_testBit M B, rootMaskCode_testBit N B]
  by_cases hAM : A ∈ M <;> by_cases hAN : A ∈ N <;>
    by_cases hBM : B ∈ M <;> by_cases hBN : B ∈ N <;>
    simp [hAM,hAN,hBM,hBN]
  exact False.elim (hind (mem_inter.mpr ⟨hAM,hAN⟩) (mem_inter.mpr ⟨hBM,hBN⟩) hne hadj)

open Classical in
theorem residual_root_union_mask_check {s : Nat} (rows : Array Nat)
    (M N : Finset (Fin s))
    (hclique : (atlasGraphOfRows rows)ᶜ.IsClique (((M ∪ N)ᶜ : Finset (Fin s)) : Set (Fin s))) :
    residualRootUnionCheck s rows (rootMaskCode M ||| rootMaskCode N) = true := by
  unfold residualRootUnionCheck
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hp
  obtain ⟨hp, hab⟩ := List.mem_filter.mp hp
  obtain ⟨ha,hb,hlt⟩ := (residual_root_pairs_membership s a b).mp hp
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  have hne : A ≠ B := by intro h; have he := congrArg Fin.val h; change a = b at he; omega
  have hadj : (atlasGraphOfRows rows).Adj A B := (residualRootAdj_iff rows A B).mp hab
  dsimp only
  rw [Nat.testBit_or, Nat.testBit_or, rootMaskCode_testBit M A, rootMaskCode_testBit N A,
    rootMaskCode_testBit M B, rootMaskCode_testBit N B]
  by_cases hAM : A ∈ M <;> by_cases hAN : A ∈ N <;>
    by_cases hBM : B ∈ M <;> by_cases hBN : B ∈ N <;>
    simp [hAM,hAN,hBM,hBN]
  have hA : A ∈ (M ∪ N)ᶜ := by simp [hAM,hAN]
  have hB : B ∈ (M ∪ N)ᶜ := by simp [hBM,hBN]
  exact False.elim ((((atlasGraphOfRows rows).compl_adj _ _).mp (hclique hA hB hne)).2 hadj)

open Classical in
theorem residual_root_cut_model_of_sets {s d budget : Nat} (outside neighbors : Array Nat)
    (M : Nat → Finset (Fin s))
    (hcard : ∀ i < d, residualRootMaskCard s (rootMaskCode (M i)) = (M i).card)
    (hdegree : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤ (M i).card)
    (hrow : ∀ i < d, (atlasGraphOfRows outside)ᶜ.CliqueFreeOn ((M i : Finset (Fin s)) : Set (Fin s)) 3)
    (hadj : ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = true →
      (atlasGraphOfRows outside)ᶜ.IsIndepSet ((M i ∩ M j : Finset (Fin s)) : Set (Fin s)))
    (hnon : ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = false →
      (atlasGraphOfRows outside)ᶜ.IsClique (((M i ∪ M j)ᶜ : Finset (Fin s)) : Set (Fin s)))
    (hbudget : ((List.range d).map fun i => (M i).card).sum ≤ budget) :
    ResidualRootCutModel s d outside neighbors budget (fun i => rootMaskCode (M i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact rootMaskCode_bound (M i)
  · intro i hi
    unfold residualRootRowCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hcard i hi]; exact hdegree i hi,
      residual_root_triangle_mask_check outside (M i) (hrow i hi)⟩
  · intro i j hi hj hij
    unfold residualRootPairCheck
    cases h : residualRootAdj neighbors i j with
    | false =>
      simpa [h] using residual_root_union_mask_check outside (M i) (M j) (hnon i j hi hj hij h)
    | true =>
      simpa [h] using residual_root_intersection_mask_check outside (M i) (M j) (hadj i j hi hj hij h)
  · have heq : (List.range d).map (fun i => residualRootMaskCard s (rootMaskCode (M i))) =
        (List.range d).map (fun i => (M i).card) := by
      apply List.map_congr_left
      intro i hi
      exact hcard i (List.mem_range.mp hi)
    simpa [heq] using hbudget

end Erdos151.Order67

end

/- Order67ResidualDensityTwelveFourRootLabeling -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_labeled_filter_card {n k : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (e : Fin k ↪ Fin n) (P : Finset (Fin n)) (hP : univ.map e = P) (x : Fin n) :
    (P.filter (G.Adj x)).card = (univ.filter (fun i => G.Adj x (e i))).card := by
  rw [← hP, filter_map, card_map]
  rfl

open Classical in
theorem residual_root_labeled_row_triangle_free {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (i : Fin d) (M : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.CliqueFreeOn (M : Set (Fin s)) 3 := by
  have heq : G.comap eS = (atlasGraphOfRows outside)ᶜ := by
    ext a b
    exact hside a b
  intro T hT hcl
  have hcl' : (G.comap eS).IsNClique 3 T := heq.symm ▸ hcl
  have hphys : G.IsNClique 3 (T.map eS) := hcl'.map.mono (map_comap_le eS G)
  apply hG _ (hphys.insert (a := eN i) ?_)
  intro w hw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hw
  exact (hM a).mp (hT ha)

open Classical in
theorem residual_root_labeled_common_independent {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    {i j : Fin d} (hij : G.Adj (eN i) (eN j)) (M N : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a))
    (hN : ∀ a, a ∈ N ↔ G.Adj (eN j) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.IsIndepSet ((M ∩ N : Finset (Fin s)) : Set (Fin s)) := by
  intro a ha b hb hab
  intro hAB
  have hphys := residual_cut_adjacent_pair_common_independent hG hij (univ : Finset (Fin n))
  apply hphys ?_ ?_ (eS.injective.ne hab) ((hside a b).mpr hAB)
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(hM a).mp (mem_inter.mp ha).1, (hN a).mp (mem_inter.mp ha).2⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(hM b).mp (mem_inter.mp hb).1, (hN b).mp (mem_inter.mp hb).2⟩

open Classical in
theorem residual_root_labeled_common_misses_clique {n s d : Nat} {G : SimpleGraph (Fin n)}
    (hGc : Gᶜ.CliqueFree 4) (outside : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hdisj : ∀ i a, eN i ≠ eS a)
    {i j : Fin d} (hij : i ≠ j) (hmiss : ¬ G.Adj (eN i) (eN j)) (M N : Finset (Fin s))
    (hM : ∀ a, a ∈ M ↔ G.Adj (eN i) (eS a))
    (hN : ∀ a, a ∈ N ↔ G.Adj (eN j) (eS a)) :
    (atlasGraphOfRows outside)ᶜ.IsClique (((M ∪ N)ᶜ : Finset (Fin s)) : Set (Fin s)) := by
  intro a ha b hb hab
  have ha' : a ∉ M ∧ a ∉ N := by simpa using ha
  have hb' : b ∉ M ∧ b ∉ N := by simpa using hb
  have hphys := residual_cut_nonadjacent_pair_common_misses_clique hGc
    (eN.injective.ne hij) hmiss ((univ : Finset (Fin s)).map eS)
    (by intro h; obtain ⟨a, _, ha⟩ := mem_map.mp h; exact hdisj i a ha.symm)
    (by intro h; obtain ⟨a, _, ha⟩ := mem_map.mp h; exact hdisj j a ha.symm)
  apply (hside a b).mp (hphys ?_ ?_ (eS.injective.ne hab))
  · simp only [mem_coe, mem_filter, mem_map, mem_univ, true_and]
    refine ⟨⟨a,rfl⟩, ?_, ?_⟩
    · intro h; exact ha'.1 ((hM a).mpr h)
    · intro h; exact ha'.2 ((hN a).mpr h)
  · simp only [mem_coe, mem_filter, mem_map, mem_univ, true_and]
    refine ⟨⟨b,rfl⟩, ?_, ?_⟩
    · intro h; exact hb'.1 ((hM b).mpr h)
    · intro h; exact hb'.2 ((hN b).mpr h)

open Classical in
noncomputable def residualRootLabeledSelection {n s d : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) (i : Nat) : Finset (Fin s) :=
  if hi : i < d then univ.filter (fun a => G.Adj (eN ⟨i, hi⟩) (eS a)) else ∅

open Classical in
theorem residual_root_labeled_cut_model {n s d budget : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (outside neighbors : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hside : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hneighbor : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hdisj : ∀ i a, eN i ≠ eS a)
    (hdegree : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤
      (residualRootLabeledSelection G eS eN i).card)
    (hbudget : ((List.range d).map fun i => (residualRootLabeledSelection G eS eN i).card).sum ≤ budget) :
    ResidualRootCutModel s d outside neighbors budget
      (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) := by
  apply residual_root_cut_model_of_sets outside neighbors (residualRootLabeledSelection G eS eN)
  · intro i hi
    exact residual_root_mask_code_card _
  · exact hdegree
  · intro i hi
    apply residual_root_labeled_row_triangle_free hG outside eS eN hside ⟨i, hi⟩
    intro a
    simp [residualRootLabeledSelection, hi]
  · intro i j hi hj hij hadj
    have hij' : G.Adj (eN ⟨i, hi⟩) (eN ⟨j, hj⟩) :=
      (hneighbor ⟨i, hi⟩ ⟨j, hj⟩).mpr ((residualRootAdj_iff neighbors _ _).mp hadj)
    apply residual_root_labeled_common_independent hG outside eS eN hside hij'
    · intro a; simp [residualRootLabeledSelection, hi]
    · intro a; simp [residualRootLabeledSelection, hj]
  · intro i j hi hj hij hnon
    have hij' : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := by intro h; exact hij (congrArg Fin.val h)
    have hmiss : ¬ G.Adj (eN ⟨i, hi⟩) (eN ⟨j, hj⟩) := by
      intro h
      have hb := (residualRootAdj_iff neighbors ⟨i, hi⟩ ⟨j, hj⟩).mpr
        ((hneighbor ⟨i, hi⟩ ⟨j, hj⟩).mp h)
      rw [hnon] at hb
      contradiction
    apply residual_root_labeled_common_misses_clique hGc outside eS eN hside hdisj hij' hmiss
    · intro a; simp [residualRootLabeledSelection, hi]
    · intro a; simp [residualRootLabeledSelection, hj]
  · exact hbudget

end Erdos151.Order67

end

/- Order67ResidualDensityTwelveFourRootProjection -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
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

end

/- Order67TenResidueBareShapes -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

noncomputable def bareIncidentVertices (G : SimpleGraph (Fin 12)) : Finset (Fin 12) := by
  classical
  exact univ.filter fun x => ∃ y, Bare G x y

end Erdos151.Order67

end

/- Order67TenResidueRootedLeaf -/

section

namespace Erdos151.Order67.TenResidueRooted

open Finset SimpleGraph

private def physicalLabel {n s d : Nat} (v : Fin n) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) :
    Label s d → Fin n
  | none => v
  | some (.inl i) => eN i
  | some (.inr i) => eS i

section Physical

variable {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
  (v : Fin 12) (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
  (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)

include hN in
private theorem neighbor_adj (i : Fin d) : G.Adj v (eN i) := by
  apply (G.mem_neighborFinset _ _).mp
  rw [← hN]
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

include hS in
private theorem nonneighbor_ne (j : Fin s) : v ≠ eS j ∧ ¬ G.Adj v (eS j) := by
  apply (G.compl_adj _ _).mp
  apply (Gᶜ.mem_neighborFinset _ _).mp
  rw [← hS]
  exact mem_map.mpr ⟨j, mem_univ _, rfl⟩

include hS hN in
private theorem physicalLabel_bijective : Function.Bijective (physicalLabel v eS eN) := by
  have hn (i : Fin d) := neighbor_adj v eN hN i
  have hs (i : Fin s) := nonneighbor_ne v eS hS i
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · rfl
    · rename_i j
      cases j with
      | inl j => exact False.elim ((hn j).ne hij)
      | inr j => exact False.elim ((hs j).1 hij)
    · rename_i i
      cases i with
      | inl i => exact False.elim ((hn i).ne hij.symm)
      | inr i => exact False.elim ((hs i).1 hij.symm)
    · rename_i i j
      cases i <;> cases j
      · exact congrArg (some ∘ Sum.inl) (eN.injective hij)
      · rename_i i j
        change eN i = eS j at hij
        exact False.elim ((hs j).2 (hij ▸ hn i))
      · rename_i i j
        change eS i = eN j at hij
        exact False.elim ((hs i).2 (hij.symm ▸ hn j))
      · exact congrArg (some ∘ Sum.inr) (eS.injective hij)
  · intro x
    by_cases hNe : v = x
    · exact ⟨none, hNe⟩
    by_cases hx : G.Adj v x
    · have hm := (G.mem_neighborFinset _ _).mpr hx
      rw [← hN] at hm
      obtain ⟨i, _, hi⟩ := mem_map.mp hm
      exact ⟨some (.inl i), hi⟩
    · have hm := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨hNe, hx⟩)
      rw [← hS] at hm
      obtain ⟨i, _, hi⟩ := mem_map.mp hm
      exact ⟨some (.inr i), hi⟩

include hS hN in
private theorem physical_adj (outside neighbors : Array Nat)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (i j : Label s d) :
    adj outside neighbors (fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)) i j = true ↔
      G.Adj (physicalLabel v eS eN i) (physicalLabel v eS eN j) := by
  have hn (i : Fin d) := neighbor_adj v eN hN i
  have hs (i : Fin s) := nonneighbor_ne v eS hS i
  have hcross (i : Fin d) (j : Fin s) :
      (rootMaskCode (residualRootLabeledSelection G eS eN i.val)).testBit j.val = true ↔
        G.Adj (eN i) (eS j) := by
    simp [rootMaskCode_testBit, residualRootLabeledSelection, i.isLt]
  cases i <;> cases j
  · simp [adj, physicalLabel]
  · rename_i j
    cases j with
    | inl j => simp [adj, physicalLabel, hn j]
    | inr j => simp [adj, physicalLabel, (hs j).2]
  · rename_i i
    cases i with
    | inl i => simp [adj, physicalLabel, G.adj_symm (hn i)]
    | inr i =>
      have hi : ¬ G.Adj (eS i) v := fun he => (hs i).2 (G.adj_symm he)
      simp [adj, physicalLabel, hi]
  · rename_i i j
    cases i <;> cases j
    · exact (residualRootAdj_iff ..).trans (hIn ..).symm
    · exact hcross ..
    · exact (hcross ..).trans (G.adj_comm _ _)
    · exact (residualRootOutsideAdj_iff ..).trans (hOut ..).symm

end Physical

private theorem endpoint_count_eq {G : SimpleGraph (Fin 12)} {l : Nat}
    (f : Fin l ≃ Fin 12) (edge : Fin l → Fin l → Bool)
    (hEdge : ∀ i j, edge i j = true ↔ G.Adj (f i) (f j)) :
    endpoints edge = (bareIncidentVertices G).card := by
  classical
  rw [endpoints_eq_slow]
  let good := fun i => (List.finRange l).any fun j =>
    edge i j && !((List.finRange l).any fun k => edge k i && edge k j)
  change ((List.finRange l).filter good).length = _
  have hCommon (i j : Fin l) :
      ((List.finRange l).any fun k => edge k i && edge k j) = true ↔
        ∃ k, G.Adj (f k) (f i) ∧ G.Adj (f k) (f j) := by
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, hEdge]
  have hGood (i : Fin l) : good i = true ↔ ∃ y, Bare G (f i) y := by
    simp only [good, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff, hEdge]
    constructor
    · rintro ⟨j, haj, hNo⟩
      exact ⟨f j, haj, fun ⟨y, hy⟩ => hNo ((hCommon i j).mpr ⟨f.symm y, by simpa using hy⟩)⟩
    · rintro ⟨y, hy, hNo⟩
      refine ⟨f.symm y, by simpa using hy, ?_⟩
      intro he
      obtain ⟨k, hk⟩ := (hCommon i (f.symm y)).mp he
      exact hNo ⟨f k, by simpa using hk⟩
  let L := (List.finRange l).filter good
  have hNodup : L.Nodup := List.Nodup.filter good (List.nodup_finRange l)
  rw [← List.toFinset_card_of_nodup hNodup]
  let inv := f.toEmbedding
  have hEq : L.toFinset.map inv = bareIncidentVertices G := by
    ext x
    simp only [L, bareIncidentVertices, mem_map, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, mem_filter, mem_univ, hGood]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨f.symm x, by simpa using hx, f.apply_symm_apply x⟩
  rw [← hEq, card_map]

private theorem no_independentQuartet {G : SimpleGraph (Fin 12)} {s d : Nat}
    (hGc : Gᶜ.CliqueFree 4) (outside neighbors : Array Nat) (masks : Nat → Nat)
    (f : Label s d ≃ Fin 12) (hAdj : ∀ i j, adj outside neighbors masks i j = true ↔ G.Adj (f i) (f j)) :
    hasIndependentQuartet (s := s) (d := d) neighbors masks = false := by
  by_contra! hNo
  have hQ : hasIndependentQuartet (s := s) (d := d) neighbors masks = true := by
    cases he : hasIndependentQuartet (s := s) (d := d) neighbors masks
    · exact False.elim (hNo he)
    · rfl
  simp only [hasIndependentQuartet, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true_eq_eq_false] at hQ
  obtain ⟨⟨⟨hd, hs⟩, ⟨h01, h02⟩, h12⟩, ⟨h03, h13⟩, h23⟩ := hQ
  let a : Label s d := some (.inl ⟨0, by omega⟩)
  let b : Label s d := some (.inl ⟨1, by omega⟩)
  let c : Label s d := some (.inl ⟨2, by omega⟩)
  let z : Label s d := some (.inr ⟨0, by omega⟩)
  have hab : ¬ G.Adj (f a) (f b) := fun he => Bool.noConfusion (h01.symm.trans ((hAdj a b).mpr he))
  have hac : ¬ G.Adj (f a) (f c) := fun he => Bool.noConfusion (h02.symm.trans ((hAdj a c).mpr he))
  have hbc : ¬ G.Adj (f b) (f c) := fun he => Bool.noConfusion (h12.symm.trans ((hAdj b c).mpr he))
  have haz : ¬ G.Adj (f a) (f z) := fun he => Bool.noConfusion (h03.symm.trans ((hAdj a z).mpr he))
  have hbz : ¬ G.Adj (f b) (f z) := fun he => Bool.noConfusion (h13.symm.trans ((hAdj b z).mpr he))
  have hcz : ¬ G.Adj (f c) (f z) := fun he => Bool.noConfusion (h23.symm.trans ((hAdj c z).mpr he))
  let T : Finset (Fin 12) := {f a, f b, f c, f z}
  have hInd : G.IsIndepSet (T : Set (Fin 12)) := by
    intro i hi j hj _ hadj
    simp only [T, mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.loopless.irrefl _ hadj
      | exact hab hadj
      | exact hac hadj
      | exact hbc hadj
      | exact haz hadj
      | exact hbz hadj
      | exact hcz hadj
      | exact hab (G.adj_symm hadj)
      | exact hac (G.adj_symm hadj)
      | exact hbc (G.adj_symm hadj)
      | exact haz (G.adj_symm hadj)
      | exact hbz (G.adj_symm hadj)
      | exact hcz (G.adj_symm hadj)
  have hCard : T.card = 4 := by simp [T, a, b, c, z, Fin.ext_iff]
  exact hGc T ⟨fun x hx y hy hxy => (G.compl_adj _ _).mpr ⟨hxy, hInd hx hy hxy⟩, hCard⟩

theorem leaf_sound {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
    (hGc : Gᶜ.CliqueFree 4) (v : Fin 12) (outside neighbors : Array Nat)
    (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (checked : leaf s d outside neighbors (fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)) = true) :
    (bareIncidentVertices G).card ≤ 5 := by
  let f := Equiv.ofBijective (physicalLabel v eS eN) (physicalLabel_bijective v eS eN hS hN)
  let m := fun k => rootMaskCode (residualRootLabeledSelection G eS eN k)
  have hAdj : ∀ i j, adj outside neighbors m i j = true ↔ G.Adj (f i) (f j) :=
    physical_adj v eS eN hS hN outside neighbors hOut hIn
  have hNo := no_independentQuartet hGc outside neighbors m f hAdj
  change (hasIndependentQuartet (s := s) (d := d) neighbors m ||
    decide (endpoints (labeledAdj s d outside neighbors m) ≤ 5)) = true at checked
  rw [hNo, Bool.false_or, decide_eq_true_eq] at checked
  rw [← endpoint_count_eq ((rootMaskLabelEquiv d s).trans f) _ (fun i j => hAdj _ _)]
  exact checked

end Erdos151.Order67.TenResidueRooted

end

/- Order67TriangleFreeAtlasFiniteCheck -/

section

namespace Erdos151.Order67

def atlasSameSupport {n : Nat} (A B : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ A ↔ i ∈ B

def atlasSupportCheck {n : Nat} (A B : Finset (Fin n)) : Bool :=
  (List.finRange n).all (fun i => decide (i ∈ A ↔ i ∈ B))

theorem atlasSupportCheck_true_iff {n : Nat} (A B : Finset (Fin n)) :
    atlasSupportCheck A B = true ↔ atlasSameSupport A B := by
  rw [atlasSupportCheck, List.all_eq_true]
  constructor
  · intro h i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i hi
    exact decide_eq_true (h i)

theorem atlasSameSupport.eq {n : Nat} {A B : Finset (Fin n)}
    (h : atlasSameSupport A B) : A = B := by
  ext i
  exact h i

def atlasAnySupport {n : Nat} (M : Finset (Fin n)) :
    List (Finset (Fin n)) → Bool
  | [] => false
  | N :: rest => atlasSupportCheck M N || atlasAnySupport M rest

theorem atlasAnySupport_sound {n : Nat} (M : Finset (Fin n))
    (candidates : List (Finset (Fin n)))
    (h : atlasAnySupport M candidates = true) :
    ∃ N ∈ candidates, atlasSameSupport M N := by
  induction candidates with
  | nil => simp [atlasAnySupport] at h
  | cons N rest ih =>
      simp only [atlasAnySupport, Bool.or_eq_true] at h
      rcases h with hN | hRest
      · exact ⟨N, by simp, (atlasSupportCheck_true_iff M N).mp hN⟩
      · obtain ⟨P, hP, hSame⟩ := ih hRest
        exact ⟨P, by simp [hP], hSame⟩

def atlasIndependentCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      !(decide (i ∈ M)) || !(decide (j ∈ M)) || decide (¬ G.Adj i j)

theorem atlasIndependentCheck_true_iff {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Fin n)) :
    atlasIndependentCheck G M = true ↔ AtlasIndependentMask G M := by
  unfold atlasIndependentCheck
  constructor
  · intro h i hiM j hjM
    have hInner := (List.all_eq_true.mp h) i (List.mem_finRange i)
    have hPair := (List.all_eq_true.mp hInner) j (List.mem_finRange j)
    simp only [Bool.or_eq_true] at hPair
    rcases hPair with hSupport | hAdj
    · rcases hSupport with hI | hJ
      · simp [hiM] at hI
      · simp [hjM] at hJ
    · exact of_decide_eq_true hAdj
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hiM : i ∈ M
    · by_cases hjM : j ∈ M
      · have hAdj : ¬ G.Adj i j := h i hiM j hjM
        simp [hiM, hjM, hAdj]
      · simp [hjM]
    · simp [hiM]

def atlasFinsetCode {n : Nat} (M : Finset (Fin n)) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).toNat

@[simp] theorem atlasFinsetCode_testBit {n : Nat} (M : Finset (Fin n))
    (i : Fin n) : (atlasFinsetCode M).testBit i.val = decide (i ∈ M) := by
  rw [atlasFinsetCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem atlasFinsetCode_lt {n : Nat} (M : Finset (Fin n)) : atlasFinsetCode M < 2 ^ n := by
  simpa [atlasFinsetCode] using
    (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (i ∈ M))).isLt

theorem atlasMaskOfNat_finsetCode {n : Nat} (M : Finset (Fin n)) :
    atlasMaskOfNat n (atlasFinsetCode M) = M := by
  ext i
  simp [atlasMaskOfNat, atlasFinsetCode_testBit]

def atlasParentRangeCoverageCheck {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n))) : Bool :=
  (List.range (2 ^ n)).all fun code =>
    if atlasIndependentCheck G (atlasMaskOfNat n code) then
      atlasAnySupport (atlasMaskOfNat n code) candidates else true

theorem atlasParentRangeCoverageCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (candidates : List (Finset (Fin n)))
    (hCheck : atlasParentRangeCoverageCheck G candidates = true) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ N ∈ candidates, M = N := by
  intro M hM
  let code := atlasFinsetCode M
  have hCode : code ∈ List.range (2 ^ n) := List.mem_range.mpr (atlasFinsetCode_lt M)
  have hAt := (List.all_eq_true.mp hCheck) code hCode
  have hMask : atlasMaskOfNat n code = M := atlasMaskOfNat_finsetCode M
  have hInd : atlasIndependentCheck G (atlasMaskOfNat n code) = true := by
    rw [hMask]
    exact (atlasIndependentCheck_true_iff G M).mpr hM
  rw [hInd] at hAt
  obtain ⟨N, hN, hSame⟩ := atlasAnySupport_sound (atlasMaskOfNat n code) candidates hAt
  have hSameM : atlasSameSupport M N := by
    intro i
    rw [← hMask]
    exact hSame i
  exact ⟨N, hN, atlasSameSupport.eq hSameM⟩

def atlasPermutationCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) &&
      decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val)

theorem atlasPermutationCheck_true {N : Nat} (_hN : 0 < N) (p inv : Array Nat)
    (hCheck : atlasPermutationCheck N p inv = true) :
    (∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val) ∧
    (∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) := by
  unfold atlasPermutationCheck at hCheck
  constructor
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
    exact of_decide_eq_true hAnd
  · intro i
    have hAt := (List.all_eq_true.mp hCheck) i (List.mem_finRange i)
    have hAnd : decide (atlasPermAt N p (atlasPermAt N inv i.val) = i.val) = true := by
      cases hFirst : decide (atlasPermAt N inv (atlasPermAt N p i.val) = i.val) <;>
        simp [hFirst] at hAt ⊢
      exact hAt
    exact of_decide_eq_true hAnd

def atlasGraphIsoCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (p : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide ((atlasInsertGraph G M).Adj i j ↔
        Q.Adj ⟨atlasPermAt (n + 1) p i.val, Nat.mod_lt _ (by omega)⟩
          ⟨atlasPermAt (n + 1) p j.val, Nat.mod_lt _ (by omega)⟩)

theorem atlasGraphIsoCheck_true {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (p inv : Array Nat) (hPerm : atlasPermutationCheck (n + 1) p inv = true)
    (hIso : atlasGraphIsoCheck G M Q p = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN p inv hPerm
  let e := atlasArrayEquiv (N := n + 1) hN p inv hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph G M).Adj i j ↔ Q.Adj (e i) (e j) := by
    intro i j
    have hI := (List.all_eq_true.mp hIso) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    have hProp := of_decide_eq_true hIJ
    simpa [e, atlasArrayEquiv, atlasPermAt] using hProp
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

def atlasPackedMask (row : Array Nat) : Nat := row[0]?.getD 0

def atlasPackedChild (row : Array Nat) : Nat := row[1]?.getD 0

def atlasPackedPerm (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + 2)]?.getD 0

def atlasPackedInv (n : Nat) (row : Array Nat) : Array Nat :=
  (List.finRange (n + 1)).toArray.map fun i => row[(i.val + n + 3)]?.getD 0

def atlasPackedMaskSet (n : Nat) (row : Array Nat) : Finset (Fin n) :=
  atlasMaskOfNat n (atlasPackedMask row)

def atlasPackedRowCheck {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat) : Bool :=
  atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasGraphIsoCheck G M Q (atlasPackedPerm n row)

theorem atlasPackedRowCheck_sound {n : Nat} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n)) (Q : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] [DecidableRel Q.Adj] (row : Array Nat)
    (hCheck : atlasPackedRowCheck G M Q row = true) :
    Nonempty (atlasInsertGraph G M ≃g Q) := by
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) <;> simp [atlasPackedRowCheck, hp] at hCheck ⊢
  have hIso : atlasGraphIsoCheck G M Q (atlasPackedPerm n row) = true := by
    have h := hCheck
    simp [atlasPackedRowCheck, hPerm] at h
    exact h
  exact atlasGraphIsoCheck_true G M Q (atlasPackedPerm n row)
    (atlasPackedInv n row) hPerm hIso

theorem atlasListForall_of_mem {α : Type*} {P : α → Prop} {l : List α}
    (hAll : List.Forall P l) {a : α} (ha : a ∈ l) : P a := by
  exact (List.forall_iff_forall_mem.mp hAll) a ha

theorem atlasPackedParentInsertionCover {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (target : Array Nat → SimpleGraph (Fin (n + 1)))
    (targetDec : ∀ row, DecidableRel (target row).Adj)
    (hTarget : ∀ row ∈ rows, target row ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck G (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => (letI := targetDec row
        atlasPackedRowCheck G (atlasPackedMaskSet n row) (target row) row = true))
      rows) :
    ∀ M : Finset (Fin n), AtlasIndependentMask G M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty (insertLastGraph G M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ :=
    atlasParentRangeCoverageCheck_sound G (rows.map (atlasPackedMaskSet n)) hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRowCheck := atlasListForall_of_mem hRows hRow
  letI := targetDec row
  have hIso := atlasPackedRowCheck_sound G (atlasPackedMaskSet n row) (target row) row hRowCheck
  rw [← hMRow] at hIso
  refine ⟨target row, hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso G M).symm.trans hIso.some⟩

def atlasRowBit (rows : Array Nat) (i j : Nat) : Bool :=
  (rows[i]?.getD 0).testBit j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasRawGraphAdj (rows : Array Nat) (i j : Nat) : Bool :=
  decide (i ≠ j) && atlasRowBit rows i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasRawInsertAdj (n : Nat) (parentRows : Array Nat) (mask i j : Nat) : Bool :=
  if i < n then
    if j < n then decide (i ≠ j) && atlasRowBit parentRows i j
    else mask.testBit i
  else if j < n then mask.testBit j else false

def atlasRowsSymmetricCheck (n : Nat) (rows : Array Nat) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide (atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)

theorem atlasRowsSymmetricCheck_true {n : Nat} (rows : Array Nat)
    (h : atlasRowsSymmetricCheck n rows = true) :
    ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val := by
  unfold atlasRowsSymmetricCheck at h
  intro i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hij := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact of_decide_eq_true hij

def atlasPermutationBoundsCheck (N : Nat) (p inv : Array Nat) : Bool :=
  (List.finRange N).all fun i =>
    decide (p[i.val]?.getD 0 < N) && decide (inv[i.val]?.getD 0 < N)

def atlasPackedNatAdjCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  (List.finRange (n + 1)).all fun i =>
    (List.finRange (n + 1)).all fun j =>
      decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))

def atlasPackedNatSymCheck (n : Nat) (parentRows childRows : Array Nat) : Bool :=
  atlasRowsSymmetricCheck n parentRows && atlasRowsSymmetricCheck (n + 1) childRows

def atlasPackedNatPermCheck (n : Nat) (row : Array Nat) : Bool :=
  atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row) &&
    atlasPermutationCheck (n + 1) (atlasPackedPerm n row) (atlasPackedInv n row)

def atlasPackedNatIsoCheck (n : Nat) (parentRows childRows row : Array Nat) : Bool :=
  atlasPackedNatSymCheck n parentRows childRows &&
    (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)

theorem atlasGraphOfRows_rawAdj {n : Nat} (rows : Array Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit rows i.val j.val = atlasRowBit rows j.val i.val)
    (i j : Fin n) :
    (atlasGraphOfRows rows).Adj i j ↔ atlasRawGraphAdj rows i.val j.val = true := by
  change i ≠ j ∧
    (atlasRowBit rows i.val j.val = true ∨ atlasRowBit rows j.val i.val = true) ↔ _
  simp [atlasRawGraphAdj, hSym i j, Fin.ext_iff]

theorem atlasInsertGraph_rawAdj {n : Nat} (parentRows : Array Nat) (mask : Nat)
    (hSym : ∀ i j : Fin n, atlasRowBit parentRows i.val j.val =
      atlasRowBit parentRows j.val i.val) (i j : Fin (n + 1)) :
    (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows) (atlasMaskOfNat n mask)).Adj i j ↔
      atlasRawInsertAdj n parentRows mask i.val j.val = true := by
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases <;>
        simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simp [atlasInsertGraph, atlasLastAdj, atlasMaskOfNat, atlasRawInsertAdj]
      | cast j =>
          simp [atlasInsertGraph, atlasLastAdj, atlasGraphOfRows, atlasRawInsertAdj,
            atlasRowBit, Fin.ext_iff]
          intro _ hbit
          have hSym' := hSym i j
          change (parentRows[i.val]?.getD 0).testBit j.val =
            (parentRows[j.val]?.getD 0).testBit i.val at hSym'
          rw [← hSym'] at hbit
          exact hbit

theorem atlasPackedNatIsoCheck_sound {n : Nat} (parentRows childRows row : Array Nat)
    (hCheck : atlasPackedNatIsoCheck n parentRows childRows row = true) :
    Nonempty (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
      (atlasMaskOfNat n (atlasPackedMask row)) ≃g
      atlasGraphOfRows (n := n + 1) childRows) := by
  have hTop : (atlasPackedNatSymCheck n parentRows childRows &&
      (atlasPackedNatPermCheck n row && atlasPackedNatAdjCheck n parentRows childRows row)) = true := by
    change atlasPackedNatIsoCheck n parentRows childRows row = true
    exact hCheck
  have hSymPair : atlasPackedNatSymCheck n parentRows childRows = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows <;> simp [hs] at hTop ⊢
  have hTail : (atlasPackedNatPermCheck n row &&
      atlasPackedNatAdjCheck n parentRows childRows row) = true := by
    cases hs : atlasPackedNatSymCheck n parentRows childRows with
    | false => simp [hs] at hTop
    | true => simpa [hs] using hTop
  have hPermPair : atlasPackedNatPermCheck n row = true := by
    cases hp : atlasPackedNatPermCheck n row <;> simp [hp] at hTail ⊢
  have hAdj : atlasPackedNatAdjCheck n parentRows childRows row = true := by
    cases hp : atlasPackedNatPermCheck n row with
    | false => simp [hp] at hTail
    | true => simpa [hp] using hTail
  have hSymPair' : (atlasRowsSymmetricCheck n parentRows &&
      atlasRowsSymmetricCheck (n + 1) childRows) = true := by
    simpa [atlasPackedNatSymCheck] using hSymPair
  have hSymParent : atlasRowsSymmetricCheck n parentRows = true := by
    cases hp : atlasRowsSymmetricCheck n parentRows <;> simp [hp] at hSymPair' ⊢
  have hSymChild : atlasRowsSymmetricCheck (n + 1) childRows = true := by
    cases hp : atlasRowsSymmetricCheck (n + 1) childRows with
    | false => simp [hp] at hSymPair'
    | true => simpa [hp] using hSymPair'
  have hPerm : atlasPermutationCheck (n + 1) (atlasPackedPerm n row)
      (atlasPackedInv n row) = true := by
    cases hp : atlasPermutationBoundsCheck (n + 1) (atlasPackedPerm n row)
        (atlasPackedInv n row) with
    | false => simp [atlasPackedNatPermCheck, hp] at hPermPair
    | true => simpa [atlasPackedNatPermCheck, hp] using hPermPair
  have hSymP := atlasRowsSymmetricCheck_true parentRows hSymParent
  have hSymQ := atlasRowsSymmetricCheck_true childRows hSymChild
  have hAdjRows := hAdj
  change ((List.finRange (n + 1)).all (fun i =>
      (List.finRange (n + 1)).all (fun j =>
        decide (atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
          atlasRawGraphAdj childRows
            (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
            (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val))))) = true at hAdjRows
  have hAdjAll : ∀ i j : Fin (n + 1),
      atlasRawInsertAdj n parentRows (atlasPackedMask row) i.val j.val =
        atlasRawGraphAdj childRows
          (atlasPermAt (n + 1) (atlasPackedPerm n row) i.val)
          (atlasPermAt (n + 1) (atlasPackedPerm n row) j.val) := by
    intro i j
    have hI := (List.all_eq_true.mp hAdjRows) i (List.mem_finRange i)
    have hIJ := (List.all_eq_true.mp hI) j (List.mem_finRange j)
    exact of_decide_eq_true hIJ
  have hN : 0 < n + 1 := Nat.zero_lt_succ n
  obtain ⟨hLeft, hRight⟩ := atlasPermutationCheck_true hN
    (atlasPackedPerm n row) (atlasPackedInv n row) hPerm
  let e := atlasArrayEquiv (N := n + 1) hN (atlasPackedPerm n row)
    (atlasPackedInv n row) hLeft hRight
  have hRel : ∀ i j : Fin (n + 1),
      (atlasInsertGraph (atlasGraphOfRows (n := n) parentRows)
        (atlasMaskOfNat n (atlasPackedMask row))).Adj i j ↔
      (atlasGraphOfRows (n := n + 1) childRows).Adj (e i) (e j) := by
    intro i j
    have hSource := atlasInsertGraph_rawAdj parentRows (atlasPackedMask row) hSymP i j
    have hTarget := atlasGraphOfRows_rawAdj (n := n + 1) childRows hSymQ (e i) (e j)
    have hEq := hAdjAll i j
    have hPermI : (e i).val = atlasPermAt (n + 1) (atlasPackedPerm n row) i.val := rfl
    have hPermJ : (e j).val = atlasPermAt (n + 1) (atlasPackedPerm n row) j.val := rfl
    rw [hPermI, hPermJ] at hTarget
    constructor
    · intro hs
      apply hTarget.mpr
      rw [← hEq]
      exact hSource.mp hs
    · intro ht
      apply hSource.mpr
      rw [hEq]
      exact hTarget.mp ht
  exact ⟨{ toEquiv := e, map_rel_iff' := by intro i j; exact (hRel i j).symm }⟩

theorem atlasPackedNatParentInsertionCover {n : Nat} (parentRows : Array Nat)
    (rows : List (Array Nat))
    (nextReps : List (SimpleGraph (Fin (n + 1))))
    (targetRows : Array Nat → Array Nat)
    (hTarget : ∀ row ∈ rows,
      atlasGraphOfRows (targetRows row) ∈ nextReps)
    (hCoverage : atlasParentRangeCoverageCheck
      (atlasGraphOfRows (n := n) parentRows)
      (rows.map (atlasPackedMaskSet n)) = true)
    (hRows : List.Forall
      (fun row => atlasPackedNatIsoCheck n parentRows (targetRows row) row = true)
      rows) :
    ∀ M : Finset (Fin n),
      AtlasIndependentMask (atlasGraphOfRows (n := n) parentRows) M →
      ∃ Q, Q ∈ nextReps ∧ Nonempty
        (insertLastGraph (atlasGraphOfRows (n := n) parentRows) M ≃g Q) := by
  intro M hM
  obtain ⟨N, hN, hSame⟩ := atlasParentRangeCoverageCheck_sound
    (atlasGraphOfRows (n := n) parentRows) (rows.map (atlasPackedMaskSet n))
    hCoverage M hM
  obtain ⟨row, hRow, hRowMask⟩ := List.mem_map.mp hN
  have hMRow : M = atlasPackedMaskSet n row := hSame.trans hRowMask.symm
  have hRaw := atlasListForall_of_mem hRows hRow
  have hIso := atlasPackedNatIsoCheck_sound parentRows (targetRows row) row hRaw
  have hMRow' : M = atlasMaskOfNat n (atlasPackedMask row) := hMRow
  rw [← hMRow'] at hIso
  refine ⟨atlasGraphOfRows (targetRows row), hTarget row hRow, ?_⟩
  exact ⟨(atlasInsertGraphIso (atlasGraphOfRows (n := n) parentRows) M).symm.trans
    hIso.some⟩

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel0 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel0Rows : Array (Array Nat) := #[
#[]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel1 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel1Rows : Array (Array Nat) := #[
#[0]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightInsert0 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel0InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 0]]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel0Insertions : Array (Array (Array Nat)) := atlasLevel0InsertionsPart0

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEight -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightGraph0 (i : Fin 1) : SimpleGraph (Fin 0) :=
  atlasGraphOfRows (atlasLevel0Rows[i.val]?.getD #[])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightGraph1 (i : Fin 1) : SimpleGraph (Fin 1) :=
  atlasGraphOfRows (atlasLevel1Rows[i.val]?.getD #[])

instance (i : Fin 1) : DecidableRel (atlasEightGraph0 i).Adj := by
  dsimp [atlasEightGraph0]
  infer_instance

instance (i : Fin 1) : DecidableRel (atlasEightGraph1 i).Adj := by
  dsimp [atlasEightGraph1]
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightReps0 : List (SimpleGraph (Fin 0)) :=
  (List.finRange 1).map atlasEightGraph0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightReps1 : List (SimpleGraph (Fin 1)) :=
  (List.finRange 1).map atlasEightGraph1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightParent0Rows : List (Array Nat) :=
  (atlasLevel0Insertions[0]?.getD #[]).toList

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightParent0Target (row : Array Nat) : SimpleGraph (Fin 1) :=
  atlasEightGraph1 ⟨atlasPackedChild row % 1, by omega⟩

instance (row : Array Nat) : DecidableRel (atlasEightParent0Target row).Adj := by
  dsimp [atlasEightParent0Target, atlasEightGraph1]
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightParent0Insert :
    ∀ M : Finset (Fin 0), AtlasIndependentMask (atlasEightGraph0 0) M →
      ∃ Q, Q ∈ atlasEightReps1 ∧
        Nonempty (insertLastGraph (atlasEightGraph0 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent0Rows,
      atlasEightParent0Target row ∈ atlasEightReps1 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 1, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph0 0)
      (atlasEightParent0Rows.map (atlasPackedMaskSet 0)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph0 0)
        (atlasPackedMaskSet 0 row) (atlasEightParent0Target row) row = true)
      atlasEightParent0Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent0Rows, atlasLevel0Insertions,
      atlasLevel0InsertionsPart0] at hrow
    subst row
    decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph0 0)
    atlasEightParent0Rows atlasEightReps1 atlasEightParent0Target
    (fun row => by
      dsimp [atlasEightParent0Target, atlasEightGraph1]
      infer_instance) hTarget hCoverage hRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightBase0 (B : SimpleGraph (Fin 0)) (hB : AtlasTriangleFree B) :
    ∃ R, R ∈ atlasEightReps0 ∧ Nonempty (B ≃g R) := by
  let R := atlasEightGraph0 0
  have hIso : B ≃g R := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    exact Fin.elim0 i
  refine ⟨R, ?_, ⟨hIso⟩⟩
  exact List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover0 :
    ∀ R, R ∈ atlasEightReps0 → ∀ M : Finset (Fin 0),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph0 0 = R := by simpa [atlasEightReps0] using hR
  have hEq : R = atlasEightGraph0 0 := hEq'.symm
  subst R
  exact atlasEightParent0Insert M hM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover1 (G : SimpleGraph (Fin 1)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps1 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps0 atlasEightReps1
    atlasEightBase0 atlasEightInsertCover0 G hG

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel2 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel2Rows : Array (Array Nat) := #[
#[0, 0],
#[2, 1]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightInsert1 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel1InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 0, 1],
#[1, 1, 0, 1, 0, 1]]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel1Insertions : Array (Array (Array Nat)) := atlasLevel1InsertionsPart0

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightStep1 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightGraph2 (i : Fin 2) : SimpleGraph (Fin 2) :=
  atlasGraphOfRows (atlasLevel2Rows[i.val]?.getD #[])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightReps2 : List (SimpleGraph (Fin 2)) :=
  (List.finRange 2).map atlasEightGraph2

instance (i : Fin 2) : DecidableRel (atlasEightGraph2 i).Adj := by
  dsimp [atlasEightGraph2]
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightParent1Rows : List (Array Nat) :=
  (atlasLevel1Insertions[0]?.getD #[]).toList

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightParent1Target (row : Array Nat) : SimpleGraph (Fin 2) :=
  atlasEightGraph2 ⟨atlasPackedChild row % 2, by omega⟩

instance (row : Array Nat) : DecidableRel (atlasEightParent1Target row).Adj := by
  dsimp [atlasEightParent1Target, atlasEightGraph2]
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightParent1Insert :
    ∀ M : Finset (Fin 1), AtlasIndependentMask (atlasEightGraph1 0) M →
      ∃ Q, Q ∈ atlasEightReps2 ∧
        Nonempty (insertLastGraph (atlasEightGraph1 0) M ≃g Q) := by
  have hTarget : ∀ row ∈ atlasEightParent1Rows,
      atlasEightParent1Target row ∈ atlasEightReps2 := by
    intro row hrow
    exact List.mem_map.mpr ⟨⟨atlasPackedChild row % 2, by omega⟩,
      List.mem_finRange _, rfl⟩
  have hCoverage : atlasParentRangeCoverageCheck (atlasEightGraph1 0)
      (atlasEightParent1Rows.map (atlasPackedMaskSet 1)) = true := by
    decide +kernel
  have hRows : List.Forall
      (fun row => atlasPackedRowCheck (atlasEightGraph1 0)
        (atlasPackedMaskSet 1 row) (atlasEightParent1Target row) row = true)
      atlasEightParent1Rows := by
    rw [List.forall_iff_forall_mem]
    intro row hrow
    simp [atlasEightParent1Rows, atlasLevel1Insertions,
      atlasLevel1InsertionsPart0] at hrow
    rcases hrow with hrow | hrow <;> subst row <;> decide +kernel
  exact atlasPackedParentInsertionCover (atlasEightGraph1 0)
    atlasEightParent1Rows atlasEightReps2 atlasEightParent1Target
    (fun row => by
      dsimp [atlasEightParent1Target, atlasEightGraph2]
      infer_instance) hTarget hCoverage hRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightStep1InsertCover :
    ∀ R, R ∈ atlasEightReps1 → ∀ M : Finset (Fin 1),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  have hEq' : atlasEightGraph1 0 = R := by simpa [atlasEightReps1] using hR
  subst R
  exact atlasEightParent1Insert M hM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover2 (G : SimpleGraph (Fin 2)) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps2 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps1 atlasEightReps2
    atlasEightCover1 atlasEightStep1InsertCover G hG

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel4 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel4Rows : Array (Array Nat) := #[
#[],
#[0,0,8,4],
#[0,8,8,6],
#[2,1,8,4],
#[4,8,9,6],
#[6,9,9,6],
#[8,8,8,7]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel5 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel5Rows : Array (Array Nat) := #[
#[],
#[],
#[],
#[0,4,2,16,8],
#[0,8,16,18,12],
#[0,12,18,18,12],
#[],
#[2,1,16,16,12],
#[4,8,17,18,12],
#[6,9,17,18,12],
#[8,16,16,17,14],
#[16,12,18,18,13],
#[],
#[24,24,24,7,7]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel6 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel6Rows : Array (Array Nat) := #[
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[0,12,18,34,36,24],
#[],
#[],
#[],
#[],
#[2,1,8,4,32,16],
#[2,1,16,32,36,24],
#[2,1,24,36,36,24],
#[],
#[2,33,24,36,36,26],
#[4,8,17,34,36,24],
#[6,9,17,34,36,24],
#[8,16,32,33,34,28],
#[],
#[8,48,48,49,14,14],
#[12,48,49,49,14,14],
#[14,49,49,49,14,14],
#[],
#[],
#[16,32,24,36,37,26],
#[],
#[],
#[18,33,24,36,37,26],
#[18,33,48,48,13,14],
#[32,12,18,34,36,25],
#[],
#[],
#[],
#[]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel7 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel7Rows : Array (Array Nat) := #[
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[2,1,24,36,68,72,48],
#[],
#[],
#[],
#[],
#[],
#[2,65,24,36,68,72,50],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[6,9,17,34,68,72,48],
#[6,25,97,98,98,28,28],
#[6,33,65,48,72,74,52],
#[],
#[],
#[],
#[],
#[],
#[10,17,96,97,98,28,28],
#[],
#[],
#[],
#[],
#[],
#[],
#[16,36,66,96,97,26,28],
#[],
#[],
#[],
#[],
#[],
#[24,40,80,67,37,82,44],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[34,65,40,68,96,21,26],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightInsert2 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel2InsertionsPart0 : Array (Array (Array Nat)) := #[
#[#[0, 0, 0, 1, 2, 0, 1, 2],
#[1, 1, 1, 0, 2, 1, 0, 2],
#[2, 1, 0, 1, 2, 0, 1, 2],
#[3, 2, 0, 1, 2, 0, 1, 2]],
#[#[0, 1, 1, 2, 0, 2, 0, 1],
#[1, 2, 2, 0, 1, 1, 2, 0],
#[2, 2, 0, 2, 1, 0, 2, 1]]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel2Insertions : Array (Array (Array Nat)) := atlasLevel2InsertionsPart0

end Erdos151.Order67

end

/- AtlasRawStep2Smoke -/

section

open Erdos151.Order67

def rawLevel2ParentChecks : Bool :=
  (List.finRange 2).all fun p =>
    (atlasLevel2Insertions[p.val]?.getD #[]).all fun row =>
      atlasPackedNatIsoCheck 2 (atlasLevel2Rows[p.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row

theorem rawLevel2ParentChecks_true : rawLevel2ParentChecks = true := by decide +kernel

end

/- AtlasCoverageStep2All -/

section

open Erdos151.Order67

def rawCoverageStep2AllChecks : Bool :=
  (List.finRange 2).all fun p =>
    atlasParentRangeCoverageCheck (atlasGraphOfRows (n := 2)
      (atlasLevel2Rows[p.val]?.getD #[]))
      ((atlasLevel2Insertions[p.val]?.getD #[]).toList.map (atlasPackedMaskSet 2))

theorem rawCoverageStep2AllChecks_true : rawCoverageStep2AllChecks = true := by decide +kernel

end

/- Order67TriangleFreeAtlasEightComplete -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def atlasGraphList {n m : Nat} (rows : Array (Array Nat)) :
    List (SimpleGraph (Fin n)) :=
  (List.finRange m).map fun i => atlasGraphOfRows (rows[i.val]?.getD #[])

theorem atlasGraphOfTarget_mem {n m : Nat} (rows : Array (Array Nat))
    (hm : 0 < m) (row : Array Nat) :
    atlasGraphOfRows (rows[(atlasPackedChild row) % m]?.getD #[]) ∈
      atlasGraphList (n := n) (m := m) rows := by
  let child : Fin m := ⟨(atlasPackedChild row) % m, Nat.mod_lt _ hm⟩
  exact List.mem_map.mpr ⟨child, List.mem_finRange _, by simp [atlasGraphList, child]⟩

theorem atlasFinRangeAllBool {m : Nat} (P : Fin m → Bool)
    (h : (List.finRange m).all P = true) (i : Fin m) : P i = true := by
  exact (List.all_eq_true.mp h) i (List.mem_finRange i)

theorem atlasFinRangeArrayRows {m : Nat} {α : Type*}
    (rows : Array (Array α)) (P : Fin m → α → Bool)
    (h : (List.finRange m).all (fun i =>
      (rows[i.val]?.getD #[]).all (P i)) = true) (i : Fin m) :
    List.Forall (fun row => P i row = true)
      ((rows[i.val]?.getD #[]).toList) := by
  have hAt := (List.all_eq_true.mp h) i (List.mem_finRange i)
  rw [List.forall_iff_forall_mem]
  intro row hrow
  exact (Array.all_eq_true_iff_forall_mem.mp hAt) row (by simpa using hrow)

theorem atlasRangeAllBool {count : Nat} (start : Nat) (P : Nat → Bool)
    (h : (List.range count).all (fun j => P (j + start)) = true)
    (p : Nat) (hlo : start ≤ p) (hhi : p < start + count) : P p = true := by
  let j := p - start
  have hj : j < count := by dsimp [j]; omega
  have hAt := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  have hEq : j + start = p := by dsimp [j]; omega
  simpa [hEq] using hAt

theorem atlasAllParentInsertionCover {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)) )
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRawRows : ∀ i : Fin N, List.Forall
      (fun row => atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
        (targetRows[(atlasPackedChild row) % M]?.getD #[]) row = true)
      ((insertions[i.val]?.getD #[]).toList))
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  intro R hR mask hMask
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
  exact atlasPackedNatParentInsertionCover
    (sourceRows[i.val]?.getD #[]) ((insertions[i.val]?.getD #[]).toList)
    (atlasGraphList (n := n + 1) (m := M) targetRows)
    (fun row => targetRows[(atlasPackedChild row) % M]?.getD #[])
    (by intro row _; exact atlasGraphOfTarget_mem targetRows hm row)
    (hCoverage i) (hRawRows i) mask hMask

theorem atlasAllParentInsertionCoverOfChecks {n N M : Nat}
    (sourceRows : Array (Array Nat)) (insertions : Array (Array (Array Nat)))
    (targetRows : Array (Array Nat))
    (hCoverage : ∀ i : Fin N,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := n) (sourceRows[i.val]?.getD #[]))
        (((insertions[i.val]?.getD #[]).toList).map (atlasPackedMaskSet n)) = true)
    (hRaw : ∀ i : Fin N,
      (insertions[i.val]?.getD #[]).all (fun row =>
        atlasPackedNatIsoCheck n (sourceRows[i.val]?.getD #[])
          (targetRows[(atlasPackedChild row) % M]?.getD #[]) row) = true)
    (hm : 0 < M) :
    ∀ R, R ∈ atlasGraphList (n := n) (m := N) sourceRows →
      ∀ mask : Finset (Fin n), AtlasIndependentMask R mask →
        ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := M) targetRows ∧
          Nonempty (insertLastGraph R mask ≃g Q) := by
  apply atlasAllParentInsertionCover sourceRows insertions targetRows hCoverage
  intro i
  rw [List.forall_iff_forall_mem]
  intro row hrow
  have hmem : row ∈ insertions[i.val]?.getD #[] := by simpa using hrow
  exact (Array.all_eq_true_iff_forall_mem.mp (hRaw i)) row hmem
  exact hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasEightReps3 : List (SimpleGraph (Fin 3)) :=
  atlasGraphList (n := 3) (m := 3) atlasLevel3Rows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightInsertCover2 :
    ∀ R, R ∈ atlasEightReps2 → ∀ M : Finset (Fin 2),
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ atlasEightReps3 ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  have hCoverage : ∀ i : Fin 2,
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[i.val]?.getD #[]))
        (((atlasLevel2Insertions[i.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2)) = true := by
    intro i
    exact atlasFinRangeAllBool (fun j =>
      atlasParentRangeCoverageCheck
        (atlasGraphOfRows (n := 2) (atlasLevel2Rows[j.val]?.getD #[]))
        (((atlasLevel2Insertions[j.val]?.getD #[]).toList).map
          (atlasPackedMaskSet 2))) rawCoverageStep2AllChecks_true i
  have hRawRows : ∀ i : Fin 2, List.Forall
      (fun row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[i.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row = true)
      ((atlasLevel2Insertions[i.val]?.getD #[]).toList) := by
    intro i
    exact atlasFinRangeArrayRows atlasLevel2Insertions
      (fun j row => atlasPackedNatIsoCheck 2
        (atlasLevel2Rows[j.val]?.getD #[])
        (atlasLevel3Rows[(atlasPackedChild row) % 3]?.getD #[]) row)
      rawLevel2ParentChecks_true i
  have hCover := atlasAllParentInsertionCover atlasLevel2Rows
    atlasLevel2Insertions atlasLevel3Rows hCoverage hRawRows (by omega)
  intro R hR M hM
  have heq : R ∈ atlasGraphList (n := 2) (m := 2) atlasLevel2Rows := by
    simpa [atlasEightReps2, atlasEightGraph2, atlasGraphList] using hR
  obtain ⟨Q, hQ, hIso⟩ := hCover R heq M hM
  exact ⟨Q, by simpa [atlasEightReps3] using hQ, hIso⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem atlasEightCover3 (G : SimpleGraph (Fin 3))
    (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ atlasEightReps3 ∧ Nonempty (G ≃g Q) :=
  triangle_free_atlas_coverage_step atlasEightReps2 atlasEightReps3
    atlasEightCover2 atlasEightInsertCover2 G hG

end Erdos151.Order67

end

namespace Erdos151.Order67
def residualAtlasGood8 : List Nat := [211, 215, 243]
end Erdos151.Order67

/- Order67ResidualRootAtlasLabels -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

theorem residual_root_side_labels {n k count : Nat} {X : SimpleGraph (Fin n)} [DecidableRel X.Adj]
    (hX : X.CliqueFree 4) (hXc : Xᶜ.CliqueFree 4) (v : Fin n)
    (hSize : (X.neighborFinset v).card = k)
    (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin k), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧
        Nonempty (B ≃g atlasGraphOfRows (n := k) (level[i.val]?.getD #[]))) :
    ∃ i : Fin count, i.val ∈ good ∧ ∃ e : Fin k ≃ X.neighborFinset v,
      ∀ a b, X.Adj (e a).val (e b).val ↔ (atlasGraphOfRows (level[i.val]?.getD #[])).Adj a b := by
  let N := X.neighborFinset v
  let f : Fin k ≃ N := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSize)).symm
  let e : Fin k ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := X.comap e
  have hTri : AtlasTriangleFree B := by
    intro a b c hab hbc hca
    have hcl : X.IsNClique 3 ({e a, e b, e c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨e a, e b, e c, hab, X.adj_symm hca, hbc, rfl⟩
    apply hX _ (hcl.insert (a := v) ?_)
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (X.mem_neighborFinset _ _).mp (f a).property
    · exact (X.mem_neighborFinset _ _).mp (f b).property
    · exact (X.mem_neighborFinset _ _).mp (f c).property
  have hFree : Bᶜ.CliqueFree 4 :=
    hXc.comap (Embedding.complEquiv (Embedding.comap e X)).isContained
  obtain ⟨i, hi, ⟨iso⟩⟩ := hCover B hTri hFree
  refine ⟨i, hi, iso.symm.toEquiv.trans f, fun a b => ?_⟩
  exact iso.symm.map_rel_iff

theorem residual_nonneighbor_atlas_labels {n s count : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n)
    (hSize : (Gᶜ.neighborFinset v).card = s) (level : Array (Array Nat)) (good : List Nat)
    (hCover : ∀ B : SimpleGraph (Fin s), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin count, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := s) (level[i.val]?.getD #[]))) :
    ∃ i : Fin count, i.val ∈ good ∧ ∃ e : Fin s ≃ Gᶜ.neighborFinset v,
      ∀ a b, G.Adj (e a).val (e b).val ↔ (atlasGraphOfRows (level[i.val]?.getD #[]))ᶜ.Adj a b := by
  obtain ⟨i, hi, e, he⟩ := residual_root_side_labels hGc (by simpa only [compl_compl] using hG)
    v hSize level good hCover
  refine ⟨i, hi, e, ?_⟩
  intro a b
  obtain rfl | hab := eq_or_ne a b
  · simp
  have hne : (e a).val ≠ (e b).val := Subtype.val_injective.ne (e.injective.ne hab)
  have h := he a b
  rw [compl_adj, and_iff_right hne] at h
  rw [compl_adj, and_iff_right hab]
  simpa only [not_not] using not_congr h

theorem residual_root_atlas_labels {n s d countS countN : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) (hDegree : G.degree v = d) (hn : n = s + d + 1)
    (levelS levelN : Array (Array Nat)) (goodS goodN : List Nat)
    (hCoverS : ∀ B : SimpleGraph (Fin s), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin countS, i.val ∈ goodS ∧
        Nonempty (B ≃g atlasGraphOfRows (n := s) (levelS[i.val]?.getD #[])))
    (hCoverN : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin countN, i.val ∈ goodN ∧
        Nonempty (B ≃g atlasGraphOfRows (n := d) (levelN[i.val]?.getD #[]))) :
    ∃ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS ∧ iN.val ∈ goodN ∧
      ∃ (eS : Fin s ≃ Gᶜ.neighborFinset v) (eN : Fin d ≃ G.neighborFinset v),
        (∀ a b, G.Adj (eS a).val (eS b).val ↔
          (atlasGraphOfRows (levelS[iS.val]?.getD #[]))ᶜ.Adj a b) ∧
        (∀ a b, G.Adj (eN a).val (eN b).val ↔
          (atlasGraphOfRows (levelN[iN.val]?.getD #[])).Adj a b) := by
  have hSSize : (Gᶜ.neighborFinset v).card = s := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hDegree]
    omega
  obtain ⟨iS, hiS, eS, hS⟩ := residual_nonneighbor_atlas_labels hG hGc v hSSize levelS goodS hCoverS
  have hNSize : (G.neighborFinset v).card = d := by rw [G.card_neighborFinset_eq_degree, hDegree]
  obtain ⟨iN, hiN, eN, hN⟩ := residual_root_side_labels hG hGc v hNSize levelN goodN hCoverN
  exact ⟨iS, iN, hiS, hiN, eS, eN, hS, hN⟩

end Erdos151.Order67

end

/- Order67TenResidueRootedPhysical -/

section

namespace Erdos151.Order67.TenResidueRooted

open Finset SimpleGraph

private theorem cross_cost_exact {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
    (v : Fin 12) (outside neighbors : Array Nat) (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hEdges : G.edgeFinset.card = 26) :
    ((List.range d).map fun i => residualRootMaskCard s (rootMaskCode (residualRootLabeledSelection G eS eN i))).sum =
      residualRootEdgeBudget s d outside neighbors 26 := by
  let isoS := residual_root_side_iso G _ eS hS (atlasGraphOfRows (n := s) outside)ᶜ hOut
  let isoN := residual_root_side_iso G _ eN hN (atlasGraphOfRows (n := d) neighbors) hIn
  have hES := isoS.card_edgeFinset_eq
  have hEN := isoN.card_edgeFinset_eq
  have hd : G.degree v = d := by rw [← G.card_neighborFinset_eq_degree, ← hN, card_map, card_univ, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v +
    (G.induce (G.neighborFinset v : Set (Fin 12))).edgeFinset.card +
    (G.induce (Gᶜ.neighborFinset v : Set (Fin 12))).edgeFinset.card +
    ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hPart
  simp only [residual_root_mask_code_card, residual_root_labeled_cross_sum v eS eN hS hN, residualRootEdgeBudget]
  omega

private def sideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) : Fin k ↪ Fin n :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_sideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) :
    univ.map (sideEmbedding e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

abbrev SideAtlas (size count : Nat) (rows : Array (Array Nat)) (good : List Nat) : Prop :=
  ∀ B : SimpleGraph (Fin size), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
    ∃ i : Fin count, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := size) (rows[i.val]?.getD #[]))

theorem physical_bare_endpoints_le_five {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    {s d countS countN : Nat} {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 26)
    (v : Fin 12) (hv : G.degree v = d) (hSize : 12 = s + d + 1) (hMin : ∀ x, d ≤ G.degree x)
    (coverS : SideAtlas s countS rowsS goodS) (coverN : SideAtlas d countN rowsN goodN)
    (checked : CheckedRootPair s d countS countN rowsS rowsN goodS goodN) :
    (bareIncidentVertices G).card ≤ 5 := by
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hOut, hIn⟩ :=
    residual_root_atlas_labels hG hGc v hv hSize rowsS rowsN goodS goodN coverS coverN
  let outside := rowsS[iS.val]?.getD #[]
  let neighbors := rowsN[iN.val]?.getD #[]
  obtain ⟨model, pairWidth⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors
    (sideEmbedding eS) (sideEmbedding eN) (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hMin hEdges.le
  have hCost := cross_cost_exact v outside neighbors (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hEdges
  have hCheck := checked iS iN hGoodS hGoodN model pairWidth hCost
  exact leaf_sound hGc v outside neighbors (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hCheck

end Erdos151.Order67.TenResidueRooted

end

/- Order67ResidualRootPairTables -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pairTableEntry (size : Nat) (outside : Array Nat) (common touching i : Nat) : Prop :=
  residualRootPackedLookup common i = residualRootIntersectionCheck size outside i ∧
    residualRootPackedLookup touching i = residualRootUnionCheck size outside i

def residualRootCommon211 : Nat := 6277101735386703152033556252591221224735761190757565006647

def residualRootTouching211 : Nat := 113379904754063446484605396734027438853412806599109687270709542313524694351872

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable211Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_211 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[211]?.getD #[]) residualRootCommon211 residualRootTouching211 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable211Block0 low
    | exact pairTable211Block1 low
    | exact pairTable211Block2 low
    | exact pairTable211Block3 low
    | exact pairTable211Block4 low
    | exact pairTable211Block5 low
    | exact pairTable211Block6 low
    | exact pairTable211Block7 low

def residualRootCommon215 : Nat := 6277101735386703152033556252591221224735761190757565006655

def residualRootTouching215 : Nat := 106142899176731184270239891312522777064822428070624114213270585184786636079104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable215Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_215 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[215]?.getD #[]) residualRootCommon215 residualRootTouching215 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable215Block0 low
    | exact pairTable215Block1 low
    | exact pairTable215Block2 low
    | exact pairTable215Block3 low
    | exact pairTable215Block4 low
    | exact pairTable215Block5 low
    | exact pairTable215Block6 low
    | exact pairTable215Block7 low

def residualRootCommon243 : Nat := 1461524025528669747587240850275508379479124939039

def residualRootTouching243 : Nat := 108047409337361090734318084105256749856096934184878864583656989250711980081152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block0 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block1 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block2 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block3 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block4 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (128 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block5 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (160 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block6 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (192 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable243Block7 :
    ∀ i : Fin 32, pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 (224 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_243 : ResidualRootPackedTablesValid 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 := by
  intro i
  have hi : i.val < 256 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 8 := by omega
  change pairTableEntry 8 (atlasLevel8Rows[243]?.getD #[]) residualRootCommon243 residualRootTouching243 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable243Block0 low
    | exact pairTable243Block1 low
    | exact pairTable243Block2 low
    | exact pairTable243Block3 low
    | exact pairTable243Block4 low
    | exact pairTable243Block5 low
    | exact pairTable243Block6 low
    | exact pairTable243Block7 low

end Erdos151.Order67

end

/- Order67TenResidueRootedDegreeThree -/

section

namespace Erdos151.Order67.TenResidueRooted

theorem coverAtlasThree : SideAtlas 3 3 atlasLevel3Rows allAtlasThree := by
  intro G hTri _
  obtain ⟨Q, hQ, ⟨f⟩⟩ := atlasEightCover3 G hTri
  change Q ∈ atlasGraphList (n := 3) (m := 3) atlasLevel3Rows at hQ
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  exact ⟨i, (by fin_cases i <;> decide), ⟨f⟩⟩

set_option maxRecDepth 100000 in
theorem checked_degree_three :
    CheckedRootPair 8 3 410 3 atlasLevel8Rows atlasLevel3Rows residualAtlasGood8 allAtlasThree := by
  intro i j hi hj masks
  dsimp only
  intro model pairWidth exactCost
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth exactCost ⊢
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_211 (check211 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_215 (check215 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_243 (check243 j hj)

end Erdos151.Order67.TenResidueRooted

end


namespace Erdos151.Order67
open SimpleGraph TenResidueRooted

private theorem decodeSideAtlas {n m : Nat} {rows : Array (Array Nat)} {good codes : List Nat}
    (hc : ∀ G : SimpleGraph (Fin n), AtlasTriangleFree G → Gᶜ.CliqueFree 4 →
      ∃ c ∈ codes, ∃ e : Equiv.Perm (Fin n),
        ∀ u v, G.Adj u v ↔ c.testBit (n * (e u).val + (e v).val) = true)
    (hm : ∀ c ∈ codes, ∃ ix : Fin m, ix.val ∈ good ∧ ∀ u v : Fin n,
      decide ((atlasGraphOfRows (n := n) (rows[ix.val]?.getD #[])).Adj u v) =
        c.testBit (n * u.val + v.val)) : SideAtlas n m rows good := by
  intro G ht hi
  obtain ⟨c, hmem, e, he⟩ := hc G ht hi
  obtain ⟨ix, hig, hm⟩ := hm c hmem
  refine ⟨ix, hig, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro a b
  rw [he a b, ← hm (e a) (e b), decide_eq_true_eq]

theorem decodedSide8 (h : ∀ G : SimpleGraph (Fin 8),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ ([6387312113610731532, 6387312113610731790, 4050076101316714770] : List Nat), ∃ e : Equiv.Perm (Fin 8),
      ∀ u v, G.Adj u v ↔ c.testBit (8 * (e u).val + (e v).val) = true) :
    SideAtlas 8 410 atlasLevel8Rows residualAtlasGood8 := by
  apply decodeSideAtlas (codes := [6387312113610731532, 6387312113610731790, 4050076101316714770]) h
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨211, by decide, by decide +kernel⟩
  · exact ⟨215, by decide, by decide +kernel⟩
  · exact ⟨243, by decide, by decide +kernel⟩
end Erdos151.Order67

open Finset SimpleGraph Erdos151.Order67 Erdos151.Order67.TenResidueRooted

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro atlas B inst hG hGc hEdges v hv
  have hmin (x : Fin 12) : 3 ≤ B.degree x := residual_degree_at_least_order_sub_nine hG hGc x
  have heq : B.degree v = 3 := by have := hmin v; omega
  have hc := physical_bare_endpoints_le_five hG hGc hEdges v heq (by decide) hmin (decodedSide8 atlas) coverAtlasThree checked_degree_three
  refine (le_of_eq ?_).trans hc
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)
