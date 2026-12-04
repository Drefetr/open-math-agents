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

namespace Erdos151.Order67
def residualAtlasGood4 : List Nat := [1, 2, 3, 4, 5, 6]
def residualAtlasGood7 : List Nat := [40, 46, 55, 56, 57, 63, 70, 76, 88]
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

def residualRootCommon40 : Nat := 79229371458530697400235921695

def residualRootTouching40 : Nat := 317523898573639890474068543595436048384

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable40Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable40Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable40Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable40Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_40 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[40]?.getD #[]) residualRootCommon40 residualRootTouching40 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable40Block0 low
    | exact pairTable40Block1 low
    | exact pairTable40Block2 low
    | exact pairTable40Block3 low

def residualRootCommon46 : Nat := 79229371532317673695074128159

def residualRootTouching46 : Nat := 317523898573639890471609578198891757568

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable46Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable46Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable46Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable46Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_46 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[46]?.getD #[]) residualRootCommon46 residualRootTouching46 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable46Block0 low
    | exact pairTable46Block1 low
    | exact pairTable46Block2 low
    | exact pairTable46Block3 low

def residualRootCommon55 : Nat := 79229371458530697400235918655

def residualRootTouching55 : Nat := 312082368929356250623329414398515085312

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable55Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable55Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable55Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable55Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_55 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[55]?.getD #[]) residualRootCommon55 residualRootTouching55 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable55Block0 low
    | exact pairTable55Block1 low
    | exact pairTable55Block2 low
    | exact pairTable55Block3 low

def residualRootCommon56 : Nat := 1213961781029399385408831

def residualRootTouching56 : Nat := 312081882782255155188271455993096830976

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable56Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable56Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable56Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable56Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_56 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[56]?.getD #[]) residualRootCommon56 residualRootTouching56 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable56Block0 low
    | exact pairTable56Block1 low
    | exact pairTable56Block2 low
    | exact pairTable56Block3 low

def residualRootCommon57 : Nat := 79229371753678602596784341311

def residualRootTouching57 : Nat := 312259094624312664869215731036717056000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable57Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable57Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable57Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable57Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_57 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[57]?.getD #[]) residualRootCommon57 residualRootTouching57 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable57Block0 low
    | exact pairTable57Block1 low
    | exact pairTable57Block2 low
    | exact pairTable57Block3 low

def residualRootCommon63 : Nat := 1213961781029399385408287

def residualRootTouching63 : Nat := 317243101918674787544794859146533928960

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable63Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable63Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable63Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable63Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_63 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[63]?.getD #[]) residualRootCommon63 residualRootTouching63 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable63Block0 low
    | exact pairTable63Block1 low
    | exact pairTable63Block2 low
    | exact pairTable63Block3 low

def residualRootCommon70 : Nat := 1213961781029347845669207

def residualRootTouching70 : Nat := 336277334564429234432037219711389270016

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable70Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable70Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable70Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable70Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_70 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[70]?.getD #[]) residualRootCommon70 residualRootTouching70 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable70Block0 low
    | exact pairTable70Block1 low
    | exact pairTable70Block2 low
    | exact pairTable70Block3 low

def residualRootCommon76 : Nat := 79228167550225751212704335639

def residualRootTouching76 : Nat := 339662546687955026173369973484671729664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable76Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable76Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable76Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable76Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_76 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[76]?.getD #[]) residualRootCommon76 residualRootTouching76 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable76Block0 low
    | exact pairTable76Block1 low
    | exact pairTable76Block2 low
    | exact pairTable76Block3 low

def residualRootCommon88 : Nat := 1213740420099423948837151

def residualRootTouching88 : Nat := 317524182503426881149922732773920997376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable88Block0 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (0 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable88Block1 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (32 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable88Block2 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (64 + i.val) := by
  unfold pairTableEntry
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairTable88Block3 :
    ∀ i : Fin 32, pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 (96 + i.val) := by
  unfold pairTableEntry
  decide +kernel

theorem residual_root_pair_tables_88 : ResidualRootPackedTablesValid 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 := by
  intro i
  have hi : i.val < 128 := i.isLt
  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega
  have hBlock : i.val / 32 < 4 := by omega
  change pairTableEntry 7 (atlasLevel7Rows[88]?.getD #[]) residualRootCommon88 residualRootTouching88 i.val
  rw [hSplit]
  generalize i.val / 32 = block at hBlock ⊢
  interval_cases block <;> first
    | exact pairTable88Block0 low
    | exact pairTable88Block1 low
    | exact pairTable88Block2 low
    | exact pairTable88Block3 low

end Erdos151.Order67

end

/- Order67TenResidueRootedNumericDegreeFourBase -/

section

namespace Erdos151.Order67.TenResidueRooted

def goodFour : List Nat := [1, 2, 3, 4, 5, 6]

abbrev packedCommon40 : Nat := 79229371458530697400235921695

abbrev packedTouching40 : Nat := 317523898573639890474068543595436048384

abbrev packedCommon46 : Nat := 79229371532317673695074128159

abbrev packedTouching46 : Nat := 317523898573639890471609578198891757568

abbrev packedCommon55 : Nat := 79229371458530697400235918655

abbrev packedTouching55 : Nat := 312082368929356250623329414398515085312

abbrev packedCommon56 : Nat := 1213961781029399385408831

abbrev packedTouching56 : Nat := 312081882782255155188271455993096830976

abbrev packedCommon57 : Nat := 79229371753678602596784341311

abbrev packedTouching57 : Nat := 312259094624312664869215731036717056000

abbrev packedCommon63 : Nat := 1213961781029399385408287

abbrev packedTouching63 : Nat := 317243101918674787544794859146533928960

abbrev packedCommon70 : Nat := 1213961781029347845669207

abbrev packedTouching70 : Nat := 336277334564429234432037219711389270016

abbrev packedCommon76 : Nat := 79228167550225751212704335639

abbrev packedTouching76 : Nat := 339662546687955026173369973484671729664

abbrev packedCommon88 : Nat := 1213740420099423948837151

abbrev packedTouching88 : Nat := 317524182503426881149922732773920997376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkOutside (i : Nat) (j : Fin 7) (common touching : Nat) : Bool :=
  checkPair 7 4 (atlasLevel7Rows[i]?.getD #[]) (atlasLevel4Rows[j.val]?.getD #[]) common touching

def checkAt (i : Nat) (j : Fin 7) (common touching : Nat) (widths : List Nat) : Bool :=
  let outside := atlasLevel7Rows[i]?.getD #[]
  let neighbors := atlasLevel4Rows[j.val]?.getD #[]
  checkWidth 7 4 outside neighbors common touching (leaf 7 4 outside neighbors) widths

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkOutside_of_profiles (i : Nat) (j : Fin 7) (common touching : Nat)
    (profiles : List (List Nat))
    (hProfiles : exactWidths 7 4 (atlasLevel4Rows[j.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[i]?.getD #[]) (atlasLevel4Rows[j.val]?.getD #[]) 26) = profiles)
    (hCheck : profiles.all (checkAt i j common touching) = true) : checkOutside i j common touching = true := by
  unfold checkOutside checkPair
  dsimp only
  rw [hProfiles]
  exact hCheck

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56A -/

section

namespace Erdos151.Order67.TenResidueRooted

private def block56_1_0_0 : List (List Nat) :=
  [[14, 22, 24, 96],
   [14, 22, 96, 24],
   [14, 100, 18, 18],
   [22, 14, 24, 96],
   [22, 14, 96, 24],
   [22, 100, 10, 10],
   [26, 38, 68, 68],
   [26, 70, 36, 36]]

private theorem leaves56_1_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) block56_1_0_0 = true := by
  decide +kernel

private def block56_1_0_1 : List (List Nat) :=
  [[38, 26, 68, 68],
   [38, 70, 24, 96],
   [38, 70, 96, 24],
   [70, 26, 36, 36],
   [70, 38, 24, 96],
   [70, 38, 96, 24],
   [100, 14, 18, 18],
   [100, 22, 10, 10]]

private theorem leaves56_1_0_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) block56_1_0_1 = true := by
  decide +kernel

private def catalogue56_1_0 : List (List Nat) :=
  block56_1_0_0 ++ block56_1_0_1

private theorem coverage56_1_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_1_0) [3, 3, 2, 2] = true := by
  decide +kernel

theorem width56_1_0 :
    checkAt 56 1 packedCommon56 packedTouching56 [3, 3, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_1_0 coverage56_1_0
  simp only [catalogue56_1_0, checkedLeaves_append, Bool.and_true, leaves56_1_0_0, leaves56_1_0_1]

private def catalogue56_2_0 : List (List Nat) :=
  []

private theorem coverage56_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_0) [3, 2, 2, 2] = true := by
  decide +kernel

theorem width56_2_0 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_0 coverage56_2_0
  rfl

private def block56_2_1_0 : List (List Nat) :=
  [[13, 20, 26, 16],
   [13, 24, 21, 16],
   [13, 24, 22, 16],
   [14, 17, 104, 16],
   [14, 18, 100, 16],
   [14, 20, 26, 16],
   [14, 24, 21, 16],
   [14, 24, 22, 16]]

private theorem leaves56_2_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_0 = true := by
  decide +kernel

private def block56_2_1_1 : List (List Nat) :=
  [[14, 96, 19, 16],
   [14, 96, 22, 16],
   [21, 12, 26, 8],
   [21, 24, 13, 8],
   [21, 24, 14, 8],
   [22, 9, 112, 8],
   [22, 10, 100, 8],
   [22, 12, 26, 8]]

private theorem leaves56_2_1_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_1 = true := by
  decide +kernel

private def block56_2_1_2 : List (List Nat) :=
  [[22, 24, 13, 8],
   [22, 24, 14, 8],
   [22, 96, 11, 8],
   [22, 96, 14, 8],
   [26, 6, 100, 4],
   [26, 12, 21, 4],
   [26, 12, 22, 4],
   [26, 20, 13, 4]]

private theorem leaves56_2_1_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_2 = true := by
  decide +kernel

private def block56_2_1_3 : List (List Nat) :=
  [[26, 20, 14, 4],
   [26, 36, 70, 4],
   [26, 68, 38, 4],
   [35, 66, 100, 64],
   [35, 96, 67, 64],
   [35, 96, 70, 64],
   [38, 24, 69, 64],
   [38, 24, 70, 64]]

private theorem leaves56_2_1_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_3 = true := by
  decide +kernel

private def block56_2_1_4 : List (List Nat) :=
  [[38, 65, 56, 64],
   [38, 66, 100, 64],
   [38, 68, 26, 64],
   [38, 96, 67, 64],
   [38, 96, 70, 64],
   [67, 34, 100, 32],
   [67, 96, 35, 32],
   [67, 96, 38, 32]]

private theorem leaves56_2_1_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_4 = true := by
  decide +kernel

private def block56_2_1_5 : List (List Nat) :=
  [[70, 24, 37, 32],
   [70, 24, 38, 32],
   [70, 33, 88, 32],
   [70, 34, 100, 32],
   [70, 36, 26, 32],
   [70, 96, 35, 32],
   [70, 96, 38, 32],
   [100, 6, 26, 2]]

private theorem leaves56_2_1_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_5 = true := by
  decide +kernel

private def block56_2_1_6 : List (List Nat) :=
  [[100, 10, 22, 2],
   [100, 18, 14, 2],
   [100, 34, 67, 2],
   [100, 34, 70, 2],
   [100, 66, 35, 2],
   [100, 66, 38, 2]]

private theorem leaves56_2_1_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_6 = true := by
  decide +kernel

private def catalogue56_2_1 : List (List Nat) :=
  block56_2_1_0 ++ block56_2_1_1 ++ block56_2_1_2 ++ block56_2_1_3 ++ block56_2_1_4 ++ block56_2_1_5 ++ block56_2_1_6

private theorem coverage56_2_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_1) [3, 2, 3, 1] = true := by
  decide +kernel

theorem width56_2_1 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 2, 3, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_1 coverage56_2_1
  simp only [catalogue56_2_1, checkedLeaves_append, Bool.and_true, leaves56_2_1_0, leaves56_2_1_1, leaves56_2_1_2, leaves56_2_1_3, leaves56_2_1_4, leaves56_2_1_5, leaves56_2_1_6]

private def block56_3_0_0 : List (List Nat) :=
  [[10, 10, 20, 100],
   [18, 18, 12, 100],
   [36, 36, 66, 26],
   [68, 68, 34, 26]]

private theorem leaves56_3_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_0_0 = true := by
  decide +kernel

private def catalogue56_3_0 : List (List Nat) :=
  block56_3_0_0

private theorem coverage56_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_0) [2, 2, 2, 3] = true := by
  decide +kernel

theorem width56_3_0 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 2, 2, 3] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_0 coverage56_3_0
  simp only [catalogue56_3_0, leaves56_3_0_0]

private def block56_3_1_0 : List (List Nat) :=
  [[10, 10, 100, 20],
   [18, 18, 100, 12],
   [36, 36, 26, 66],
   [68, 68, 26, 34]]

private theorem leaves56_3_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_1_0 = true := by
  decide +kernel

private def catalogue56_3_1 : List (List Nat) :=
  block56_3_1_0

private theorem coverage56_3_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_1) [2, 2, 3, 2] = true := by
  decide +kernel

theorem width56_3_1 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 2, 3, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_1 coverage56_3_1
  simp only [catalogue56_3_1, leaves56_3_1_0]

private def block56_3_2_0 : List (List Nat) :=
  [[12, 100, 18, 18],
   [20, 100, 10, 10],
   [34, 26, 68, 68],
   [66, 26, 36, 36]]

private theorem leaves56_3_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_2_0 = true := by
  decide +kernel

private def catalogue56_3_2 : List (List Nat) :=
  block56_3_2_0

private theorem coverage56_3_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_2) [2, 3, 2, 2] = true := by
  decide +kernel

theorem width56_3_2 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 3, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_2 coverage56_3_2
  simp only [catalogue56_3_2, leaves56_3_2_0]

private def block56_3_3_0 : List (List Nat) :=
  [[26, 34, 68, 68],
   [26, 66, 36, 36],
   [100, 12, 18, 18],
   [100, 20, 10, 10]]

private theorem leaves56_3_3_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_3_0 = true := by
  decide +kernel

private def catalogue56_3_3 : List (List Nat) :=
  block56_3_3_0

private theorem coverage56_3_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_3) [3, 2, 2, 2] = true := by
  decide +kernel

theorem width56_3_3 :
    checkAt 56 3 packedCommon56 packedTouching56 [3, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_3 coverage56_3_3
  simp only [catalogue56_3_3, leaves56_3_3_0]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56B -/

section

namespace Erdos151.Order67.TenResidueRooted

private def block56_2_2_0 : List (List Nat) :=
  [[13, 21, 24, 16],
   [13, 22, 24, 16],
   [13, 26, 20, 16],
   [14, 19, 96, 16],
   [14, 21, 24, 16],
   [14, 22, 24, 16],
   [14, 22, 96, 16],
   [14, 26, 20, 16]]

private theorem leaves56_2_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_0 = true := by
  decide +kernel

private def block56_2_2_1 : List (List Nat) :=
  [[14, 100, 18, 16],
   [14, 104, 17, 16],
   [21, 13, 24, 8],
   [21, 14, 24, 8],
   [21, 26, 12, 8],
   [22, 11, 96, 8],
   [22, 13, 24, 8],
   [22, 14, 24, 8]]

private theorem leaves56_2_2_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_1 = true := by
  decide +kernel

private def block56_2_2_2 : List (List Nat) :=
  [[22, 14, 96, 8],
   [22, 26, 12, 8],
   [22, 100, 10, 8],
   [22, 112, 9, 8],
   [26, 13, 20, 4],
   [26, 14, 20, 4],
   [26, 21, 12, 4],
   [26, 22, 12, 4]]

private theorem leaves56_2_2_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_2 = true := by
  decide +kernel

private def block56_2_2_3 : List (List Nat) :=
  [[26, 38, 68, 4],
   [26, 70, 36, 4],
   [26, 100, 6, 4],
   [35, 67, 96, 64],
   [35, 70, 96, 64],
   [35, 100, 66, 64],
   [38, 26, 68, 64],
   [38, 56, 65, 64]]

private theorem leaves56_2_2_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_3 = true := by
  decide +kernel

private def block56_2_2_4 : List (List Nat) :=
  [[38, 67, 96, 64],
   [38, 69, 24, 64],
   [38, 70, 24, 64],
   [38, 70, 96, 64],
   [38, 100, 66, 64],
   [67, 35, 96, 32],
   [67, 38, 96, 32],
   [67, 100, 34, 32]]

private theorem leaves56_2_2_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_4 = true := by
  decide +kernel

private def block56_2_2_5 : List (List Nat) :=
  [[70, 26, 36, 32],
   [70, 35, 96, 32],
   [70, 37, 24, 32],
   [70, 38, 24, 32],
   [70, 38, 96, 32],
   [70, 88, 33, 32],
   [70, 100, 34, 32],
   [100, 14, 18, 2]]

private theorem leaves56_2_2_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_5 = true := by
  decide +kernel

private def block56_2_2_6 : List (List Nat) :=
  [[100, 22, 10, 2],
   [100, 26, 6, 2],
   [100, 35, 66, 2],
   [100, 38, 66, 2],
   [100, 67, 34, 2],
   [100, 70, 34, 2]]

private theorem leaves56_2_2_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_6 = true := by
  decide +kernel

private def catalogue56_2_2 : List (List Nat) :=
  block56_2_2_0 ++ block56_2_2_1 ++ block56_2_2_2 ++ block56_2_2_3 ++ block56_2_2_4 ++ block56_2_2_5 ++ block56_2_2_6

private theorem coverage56_2_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_2) [3, 3, 2, 1] = true := by
  decide +kernel

theorem width56_2_2 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 3, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_2 coverage56_2_2
  simp only [catalogue56_2_2, checkedLeaves_append, Bool.and_true, leaves56_2_2_0, leaves56_2_2_1, leaves56_2_2_2, leaves56_2_2_3, leaves56_2_2_4, leaves56_2_2_5, leaves56_2_2_6]

private def catalogue56_2_3 : List (List Nat) :=
  []

private theorem coverage56_2_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_3) [4, 2, 2, 1] = true := by
  decide +kernel

theorem width56_2_3 :
    checkAt 56 2 packedCommon56 packedTouching56 [4, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_3 coverage56_2_3
  rfl

private def block56_4_0_0 : List (List Nat) :=
  [[6, 24, 5, 96],
   [6, 96, 3, 24],
   [24, 6, 96, 5],
   [96, 6, 24, 3]]

private theorem leaves56_4_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_0_0 = true := by
  decide +kernel

private def catalogue56_4_0 : List (List Nat) :=
  block56_4_0_0

private theorem coverage56_4_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_0) [2, 2, 2, 2] = true := by
  decide +kernel

theorem width56_4_0 :
    checkAt 56 4 packedCommon56 packedTouching56 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_0 coverage56_4_0
  simp only [catalogue56_4_0, leaves56_4_0_0]

private def block56_4_1_0 : List (List Nat) :=
  [[6, 26, 4, 96],
   [6, 100, 2, 24],
   [10, 100, 2, 20],
   [12, 21, 8, 18],
   [12, 22, 8, 17],
   [12, 22, 8, 18],
   [12, 26, 4, 17],
   [12, 26, 4, 18]]

private theorem leaves56_4_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_0 = true := by
  decide +kernel

private def block56_4_1_1 : List (List Nat) :=
  [[18, 100, 2, 12],
   [20, 13, 16, 10],
   [20, 14, 16, 9],
   [20, 14, 16, 10],
   [20, 26, 4, 9],
   [20, 26, 4, 10],
   [24, 13, 16, 5],
   [24, 13, 16, 6]]

private theorem leaves56_4_1_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_1 = true := by
  decide +kernel

private def block56_4_1_2 : List (List Nat) :=
  [[24, 14, 16, 5],
   [24, 21, 8, 5],
   [24, 21, 8, 6],
   [24, 22, 8, 5],
   [24, 38, 64, 5],
   [24, 70, 32, 5],
   [34, 67, 32, 68],
   [34, 70, 32, 65]]

private theorem leaves56_4_1_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_2 = true := by
  decide +kernel

private def block56_4_1_3 : List (List Nat) :=
  [[34, 70, 32, 68],
   [34, 100, 2, 65],
   [34, 100, 2, 68],
   [36, 26, 4, 66],
   [66, 35, 64, 36],
   [66, 38, 64, 33],
   [66, 38, 64, 36],
   [66, 100, 2, 33]]

private theorem leaves56_4_1_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_3 = true := by
  decide +kernel

private def block56_4_1_4 : List (List Nat) :=
  [[66, 100, 2, 36],
   [68, 26, 4, 34],
   [96, 14, 16, 3],
   [96, 22, 8, 3],
   [96, 35, 64, 3],
   [96, 35, 64, 6],
   [96, 38, 64, 3],
   [96, 67, 32, 3]]

private theorem leaves56_4_1_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_4 = true := by
  decide +kernel

private def block56_4_1_5 : List (List Nat) :=
  [[96, 67, 32, 6],
   [96, 70, 32, 3]]

private theorem leaves56_4_1_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_5 = true := by
  decide +kernel

private def catalogue56_4_1 : List (List Nat) :=
  block56_4_1_0 ++ block56_4_1_1 ++ block56_4_1_2 ++ block56_4_1_3 ++ block56_4_1_4 ++ block56_4_1_5

private theorem coverage56_4_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_1) [2, 3, 1, 2] = true := by
  decide +kernel

theorem width56_4_1 :
    checkAt 56 4 packedCommon56 packedTouching56 [2, 3, 1, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_1 coverage56_4_1
  simp only [catalogue56_4_1, checkedLeaves_append, Bool.and_true, leaves56_4_1_0, leaves56_4_1_1, leaves56_4_1_2, leaves56_4_1_3, leaves56_4_1_4, leaves56_4_1_5]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56C -/

section

namespace Erdos151.Order67.TenResidueRooted

private def block56_4_2_0 : List (List Nat) :=
  [[13, 20, 10, 16],
   [13, 24, 5, 16],
   [13, 24, 6, 16],
   [14, 20, 9, 16],
   [14, 20, 10, 16],
   [14, 24, 5, 16],
   [14, 96, 3, 16],
   [21, 12, 18, 8]]

private theorem leaves56_4_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_0 = true := by
  decide +kernel

private def block56_4_2_1 : List (List Nat) :=
  [[21, 24, 5, 8],
   [21, 24, 6, 8],
   [22, 12, 17, 8],
   [22, 12, 18, 8],
   [22, 24, 5, 8],
   [22, 96, 3, 8],
   [26, 6, 96, 4],
   [26, 12, 17, 4]]

private theorem leaves56_4_2_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_1 = true := by
  decide +kernel

private def block56_4_2_2 : List (List Nat) :=
  [[26, 12, 18, 4],
   [26, 20, 9, 4],
   [26, 20, 10, 4],
   [26, 36, 66, 4],
   [26, 68, 34, 4],
   [35, 66, 36, 64],
   [35, 96, 3, 64],
   [35, 96, 6, 64]]

private theorem leaves56_4_2_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_2 = true := by
  decide +kernel

private def block56_4_2_3 : List (List Nat) :=
  [[38, 24, 5, 64],
   [38, 66, 33, 64],
   [38, 66, 36, 64],
   [38, 96, 3, 64],
   [67, 34, 68, 32],
   [67, 96, 3, 32],
   [67, 96, 6, 32],
   [70, 24, 5, 32]]

private theorem leaves56_4_2_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_3 = true := by
  decide +kernel

private def block56_4_2_4 : List (List Nat) :=
  [[70, 34, 65, 32],
   [70, 34, 68, 32],
   [70, 96, 3, 32],
   [100, 6, 24, 2],
   [100, 10, 20, 2],
   [100, 18, 12, 2],
   [100, 34, 65, 2],
   [100, 34, 68, 2]]

private theorem leaves56_4_2_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_4 = true := by
  decide +kernel

private def block56_4_2_5 : List (List Nat) :=
  [[100, 66, 33, 2],
   [100, 66, 36, 2]]

private theorem leaves56_4_2_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_5 = true := by
  decide +kernel

private def catalogue56_4_2 : List (List Nat) :=
  block56_4_2_0 ++ block56_4_2_1 ++ block56_4_2_2 ++ block56_4_2_3 ++ block56_4_2_4 ++ block56_4_2_5

private theorem coverage56_4_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_2) [3, 2, 2, 1] = true := by
  decide +kernel

theorem width56_4_2 :
    checkAt 56 4 packedCommon56 packedTouching56 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_2 coverage56_4_2
  simp only [catalogue56_4_2, checkedLeaves_append, Bool.and_true, leaves56_4_2_0, leaves56_4_2_1, leaves56_4_2_2, leaves56_4_2_3, leaves56_4_2_4, leaves56_4_2_5]

private def block56_4_3_0 : List (List Nat) :=
  [[13, 21, 8, 16],
   [13, 22, 8, 16],
   [13, 26, 4, 16],
   [14, 21, 8, 16],
   [14, 22, 8, 16],
   [14, 26, 4, 16],
   [14, 100, 2, 16],
   [21, 13, 16, 8]]

private theorem leaves56_4_3_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_0 = true := by
  decide +kernel

private def block56_4_3_1 : List (List Nat) :=
  [[21, 14, 16, 8],
   [21, 26, 4, 8],
   [22, 13, 16, 8],
   [22, 14, 16, 8],
   [22, 26, 4, 8],
   [22, 100, 2, 8],
   [26, 13, 16, 4],
   [26, 14, 16, 4]]

private theorem leaves56_4_3_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_1 = true := by
  decide +kernel

private def block56_4_3_2 : List (List Nat) :=
  [[26, 21, 8, 4],
   [26, 22, 8, 4],
   [26, 38, 64, 4],
   [26, 70, 32, 4],
   [26, 100, 2, 4],
   [35, 67, 32, 64],
   [35, 70, 32, 64],
   [35, 100, 2, 64]]

private theorem leaves56_4_3_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_2 = true := by
  decide +kernel

private def block56_4_3_3 : List (List Nat) :=
  [[38, 26, 4, 64],
   [38, 67, 32, 64],
   [38, 70, 32, 64],
   [38, 100, 2, 64],
   [67, 35, 64, 32],
   [67, 38, 64, 32],
   [67, 100, 2, 32],
   [70, 26, 4, 32]]

private theorem leaves56_4_3_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_3 = true := by
  decide +kernel

private def block56_4_3_4 : List (List Nat) :=
  [[70, 35, 64, 32],
   [70, 38, 64, 32],
   [70, 100, 2, 32],
   [100, 14, 16, 2],
   [100, 22, 8, 2],
   [100, 26, 4, 2],
   [100, 35, 64, 2],
   [100, 38, 64, 2]]

private theorem leaves56_4_3_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_4 = true := by
  decide +kernel

private def block56_4_3_5 : List (List Nat) :=
  [[100, 67, 32, 2],
   [100, 70, 32, 2]]

private theorem leaves56_4_3_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_5 = true := by
  decide +kernel

private def catalogue56_4_3 : List (List Nat) :=
  block56_4_3_0 ++ block56_4_3_1 ++ block56_4_3_2 ++ block56_4_3_3 ++ block56_4_3_4 ++ block56_4_3_5

private theorem coverage56_4_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_3) [3, 3, 1, 1] = true := by
  decide +kernel

theorem width56_4_3 :
    checkAt 56 4 packedCommon56 packedTouching56 [3, 3, 1, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_3 coverage56_4_3
  simp only [catalogue56_4_3, checkedLeaves_append, Bool.and_true, leaves56_4_3_0, leaves56_4_3_1, leaves56_4_3_2, leaves56_4_3_3, leaves56_4_3_4, leaves56_4_3_5]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56D -/

section

namespace Erdos151.Order67.TenResidueRooted

private def catalogue56_6_0 : List (List Nat) :=
  []

private theorem coverage56_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_0) [2, 2, 2, 2] = true := by
  decide +kernel

theorem width56_6_0 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_0 coverage56_6_0
  rfl

private def catalogue56_6_1 : List (List Nat) :=
  []

private theorem coverage56_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_1) [2, 2, 3, 1] = true := by
  decide +kernel

theorem width56_6_1 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 3, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_1 coverage56_6_1
  rfl

private def catalogue56_6_2 : List (List Nat) :=
  []

private theorem coverage56_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_2) [2, 2, 4, 0] = true := by
  decide +kernel

theorem width56_6_2 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 4, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_2 coverage56_6_2
  rfl

private def catalogue56_6_3 : List (List Nat) :=
  []

private theorem coverage56_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_3) [2, 3, 2, 1] = true := by
  decide +kernel

theorem width56_6_3 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 3, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_3 coverage56_6_3
  rfl

private def block56_6_4_0 : List (List Nat) :=
  [[6, 26, 100, 0],
   [6, 100, 26, 0],
   [9, 22, 112, 0],
   [9, 112, 22, 0],
   [10, 22, 100, 0],
   [10, 100, 22, 0],
   [12, 21, 26, 0],
   [12, 22, 26, 0]]

private theorem leaves56_6_4_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_0 = true := by
  decide +kernel

private def block56_6_4_1 : List (List Nat) :=
  [[12, 26, 21, 0],
   [12, 26, 22, 0],
   [12, 49, 82, 0],
   [12, 50, 81, 0],
   [12, 81, 50, 0],
   [12, 82, 49, 0],
   [17, 14, 104, 0],
   [17, 104, 14, 0]]

private theorem leaves56_6_4_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_1 = true := by
  decide +kernel

private def block56_6_4_2 : List (List Nat) :=
  [[18, 14, 100, 0],
   [18, 100, 14, 0],
   [20, 13, 26, 0],
   [20, 14, 26, 0],
   [20, 26, 13, 0],
   [20, 26, 14, 0],
   [20, 41, 74, 0],
   [20, 42, 73, 0]]

private theorem leaves56_6_4_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_2 = true := by
  decide +kernel

private def block56_6_4_3 : List (List Nat) :=
  [[20, 73, 42, 0],
   [20, 74, 41, 0],
   [24, 13, 21, 0],
   [24, 13, 22, 0],
   [24, 14, 21, 0],
   [24, 14, 22, 0],
   [24, 21, 13, 0],
   [24, 21, 14, 0]]

private theorem leaves56_6_4_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_3 = true := by
  decide +kernel

private def block56_6_4_4 : List (List Nat) :=
  [[24, 22, 13, 0],
   [24, 22, 14, 0],
   [24, 37, 70, 0],
   [24, 38, 69, 0],
   [24, 38, 70, 0],
   [24, 69, 38, 0],
   [24, 70, 37, 0],
   [24, 70, 38, 0]]

private theorem leaves56_6_4_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_4 = true := by
  decide +kernel

private def block56_6_4_5 : List (List Nat) :=
  [[33, 70, 88, 0],
   [33, 88, 70, 0],
   [34, 67, 100, 0],
   [34, 70, 100, 0],
   [34, 73, 84, 0],
   [34, 76, 81, 0],
   [34, 81, 76, 0],
   [34, 84, 73, 0]]

private theorem leaves56_6_4_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_5 = true := by
  decide +kernel

private def block56_6_4_6 : List (List Nat) :=
  [[34, 100, 67, 0],
   [34, 100, 70, 0],
   [36, 26, 70, 0],
   [36, 70, 26, 0],
   [65, 38, 56, 0],
   [65, 56, 38, 0],
   [66, 35, 100, 0],
   [66, 38, 100, 0]]

private theorem leaves56_6_4_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_6 = true := by
  decide +kernel

private def block56_6_4_7 : List (List Nat) :=
  [[66, 41, 52, 0],
   [66, 44, 49, 0],
   [66, 49, 44, 0],
   [66, 52, 41, 0],
   [66, 100, 35, 0],
   [66, 100, 38, 0],
   [68, 26, 38, 0],
   [68, 38, 26, 0]]

private theorem leaves56_6_4_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_7 = true := by
  decide +kernel

private def block56_6_4_8 : List (List Nat) :=
  [[96, 11, 22, 0],
   [96, 14, 19, 0],
   [96, 14, 22, 0],
   [96, 19, 14, 0],
   [96, 22, 11, 0],
   [96, 22, 14, 0],
   [96, 35, 67, 0],
   [96, 35, 70, 0]]

private theorem leaves56_6_4_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_8 = true := by
  decide +kernel

private def block56_6_4_9 : List (List Nat) :=
  [[96, 38, 67, 0],
   [96, 38, 70, 0],
   [96, 67, 35, 0],
   [96, 67, 38, 0],
   [96, 70, 35, 0],
   [96, 70, 38, 0]]

private theorem leaves56_6_4_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_9 = true := by
  decide +kernel

private def catalogue56_6_4 : List (List Nat) :=
  block56_6_4_0 ++ block56_6_4_1 ++ block56_6_4_2 ++ block56_6_4_3 ++ block56_6_4_4 ++ block56_6_4_5 ++ block56_6_4_6 ++ block56_6_4_7 ++ block56_6_4_8 ++ block56_6_4_9

private theorem coverage56_6_4 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_4) [2, 3, 3, 0] = true := by
  decide +kernel

theorem width56_6_4 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 3, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_4 coverage56_6_4
  simp only [catalogue56_6_4, checkedLeaves_append, Bool.and_true, leaves56_6_4_0, leaves56_6_4_1, leaves56_6_4_2, leaves56_6_4_3, leaves56_6_4_4, leaves56_6_4_5, leaves56_6_4_6, leaves56_6_4_7, leaves56_6_4_8, leaves56_6_4_9]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56E -/

section

namespace Erdos151.Order67.TenResidueRooted

private def catalogue56_6_5 : List (List Nat) :=
  []

private theorem coverage56_6_5 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_5) [2, 4, 2, 0] = true := by
  decide +kernel

theorem width56_6_5 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 4, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_5 coverage56_6_5
  rfl

private def catalogue56_6_6 : List (List Nat) :=
  []

private theorem coverage56_6_6 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_6) [3, 2, 2, 1] = true := by
  decide +kernel

theorem width56_6_6 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_6 coverage56_6_6
  rfl

private def block56_6_7_0 : List (List Nat) :=
  [[11, 96, 22, 0],
   [13, 20, 26, 0],
   [13, 24, 21, 0],
   [13, 24, 22, 0],
   [14, 17, 104, 0],
   [14, 18, 100, 0],
   [14, 20, 26, 0],
   [14, 24, 21, 0]]

private theorem leaves56_6_7_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_0 = true := by
  decide +kernel

private def block56_6_7_1 : List (List Nat) :=
  [[14, 24, 22, 0],
   [14, 96, 19, 0],
   [14, 96, 22, 0],
   [19, 96, 14, 0],
   [21, 12, 26, 0],
   [21, 24, 13, 0],
   [21, 24, 14, 0],
   [22, 9, 112, 0]]

private theorem leaves56_6_7_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_1 = true := by
  decide +kernel

private def block56_6_7_2 : List (List Nat) :=
  [[22, 10, 100, 0],
   [22, 12, 26, 0],
   [22, 24, 13, 0],
   [22, 24, 14, 0],
   [22, 96, 11, 0],
   [22, 96, 14, 0],
   [26, 6, 100, 0],
   [26, 12, 21, 0]]

private theorem leaves56_6_7_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_2 = true := by
  decide +kernel

private def block56_6_7_3 : List (List Nat) :=
  [[26, 12, 22, 0],
   [26, 20, 13, 0],
   [26, 20, 14, 0],
   [26, 36, 70, 0],
   [26, 68, 38, 0],
   [35, 66, 100, 0],
   [35, 96, 67, 0],
   [35, 96, 70, 0]]

private theorem leaves56_6_7_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_3 = true := by
  decide +kernel

private def block56_6_7_4 : List (List Nat) :=
  [[37, 24, 70, 0],
   [38, 24, 69, 0],
   [38, 24, 70, 0],
   [38, 65, 56, 0],
   [38, 66, 100, 0],
   [38, 68, 26, 0],
   [38, 96, 67, 0],
   [38, 96, 70, 0]]

private theorem leaves56_6_7_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_4 = true := by
  decide +kernel

private def block56_6_7_5 : List (List Nat) :=
  [[41, 20, 74, 0],
   [41, 66, 52, 0],
   [42, 20, 73, 0],
   [44, 66, 49, 0],
   [49, 12, 82, 0],
   [49, 66, 44, 0],
   [50, 12, 81, 0],
   [52, 66, 41, 0]]

private theorem leaves56_6_7_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_5 = true := by
  decide +kernel

private def block56_6_7_6 : List (List Nat) :=
  [[56, 65, 38, 0],
   [67, 34, 100, 0],
   [67, 96, 35, 0],
   [67, 96, 38, 0],
   [69, 24, 38, 0],
   [70, 24, 37, 0],
   [70, 24, 38, 0],
   [70, 33, 88, 0]]

private theorem leaves56_6_7_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_6 = true := by
  decide +kernel

private def block56_6_7_7 : List (List Nat) :=
  [[70, 34, 100, 0],
   [70, 36, 26, 0],
   [70, 96, 35, 0],
   [70, 96, 38, 0],
   [73, 20, 42, 0],
   [73, 34, 84, 0],
   [74, 20, 41, 0],
   [76, 34, 81, 0]]

private theorem leaves56_6_7_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_7 = true := by
  decide +kernel

private def block56_6_7_8 : List (List Nat) :=
  [[81, 12, 50, 0],
   [81, 34, 76, 0],
   [82, 12, 49, 0],
   [84, 34, 73, 0],
   [88, 33, 70, 0],
   [100, 6, 26, 0],
   [100, 10, 22, 0],
   [100, 18, 14, 0]]

private theorem leaves56_6_7_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_8 = true := by
  decide +kernel

private def block56_6_7_9 : List (List Nat) :=
  [[100, 34, 67, 0],
   [100, 34, 70, 0],
   [100, 66, 35, 0],
   [100, 66, 38, 0],
   [104, 17, 14, 0],
   [112, 9, 22, 0]]

private theorem leaves56_6_7_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_9 = true := by
  decide +kernel

private def catalogue56_6_7 : List (List Nat) :=
  block56_6_7_0 ++ block56_6_7_1 ++ block56_6_7_2 ++ block56_6_7_3 ++ block56_6_7_4 ++ block56_6_7_5 ++ block56_6_7_6 ++ block56_6_7_7 ++ block56_6_7_8 ++ block56_6_7_9

private theorem coverage56_6_7 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_7) [3, 2, 3, 0] = true := by
  decide +kernel

theorem width56_6_7 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_7 coverage56_6_7
  simp only [catalogue56_6_7, checkedLeaves_append, Bool.and_true, leaves56_6_7_0, leaves56_6_7_1, leaves56_6_7_2, leaves56_6_7_3, leaves56_6_7_4, leaves56_6_7_5, leaves56_6_7_6, leaves56_6_7_7, leaves56_6_7_8, leaves56_6_7_9]

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumeric56F -/

section

namespace Erdos151.Order67.TenResidueRooted

private def block56_6_8_0 : List (List Nat) :=
  [[11, 22, 96, 0],
   [13, 21, 24, 0],
   [13, 22, 24, 0],
   [13, 26, 20, 0],
   [14, 19, 96, 0],
   [14, 21, 24, 0],
   [14, 22, 24, 0],
   [14, 22, 96, 0]]

private theorem leaves56_6_8_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_0 = true := by
  decide +kernel

private def block56_6_8_1 : List (List Nat) :=
  [[14, 26, 20, 0],
   [14, 100, 18, 0],
   [14, 104, 17, 0],
   [19, 14, 96, 0],
   [21, 13, 24, 0],
   [21, 14, 24, 0],
   [21, 26, 12, 0],
   [22, 11, 96, 0]]

private theorem leaves56_6_8_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_1 = true := by
  decide +kernel

private def block56_6_8_2 : List (List Nat) :=
  [[22, 13, 24, 0],
   [22, 14, 24, 0],
   [22, 14, 96, 0],
   [22, 26, 12, 0],
   [22, 100, 10, 0],
   [22, 112, 9, 0],
   [26, 13, 20, 0],
   [26, 14, 20, 0]]

private theorem leaves56_6_8_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_2 = true := by
  decide +kernel

private def block56_6_8_3 : List (List Nat) :=
  [[26, 21, 12, 0],
   [26, 22, 12, 0],
   [26, 38, 68, 0],
   [26, 70, 36, 0],
   [26, 100, 6, 0],
   [35, 67, 96, 0],
   [35, 70, 96, 0],
   [35, 100, 66, 0]]

private theorem leaves56_6_8_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_3 = true := by
  decide +kernel

private def block56_6_8_4 : List (List Nat) :=
  [[37, 70, 24, 0],
   [38, 26, 68, 0],
   [38, 56, 65, 0],
   [38, 67, 96, 0],
   [38, 69, 24, 0],
   [38, 70, 24, 0],
   [38, 70, 96, 0],
   [38, 100, 66, 0]]

private theorem leaves56_6_8_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_4 = true := by
  decide +kernel

private def block56_6_8_5 : List (List Nat) :=
  [[41, 52, 66, 0],
   [41, 74, 20, 0],
   [42, 73, 20, 0],
   [44, 49, 66, 0],
   [49, 44, 66, 0],
   [49, 82, 12, 0],
   [50, 81, 12, 0],
   [52, 41, 66, 0]]

private theorem leaves56_6_8_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_5 = true := by
  decide +kernel

private def block56_6_8_6 : List (List Nat) :=
  [[56, 38, 65, 0],
   [67, 35, 96, 0],
   [67, 38, 96, 0],
   [67, 100, 34, 0],
   [69, 38, 24, 0],
   [70, 26, 36, 0],
   [70, 35, 96, 0],
   [70, 37, 24, 0]]

private theorem leaves56_6_8_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_6 = true := by
  decide +kernel

private def block56_6_8_7 : List (List Nat) :=
  [[70, 38, 24, 0],
   [70, 38, 96, 0],
   [70, 88, 33, 0],
   [70, 100, 34, 0],
   [73, 42, 20, 0],
   [73, 84, 34, 0],
   [74, 41, 20, 0],
   [76, 81, 34, 0]]

private theorem leaves56_6_8_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_7 = true := by
  decide +kernel

private def block56_6_8_8 : List (List Nat) :=
  [[81, 50, 12, 0],
   [81, 76, 34, 0],
   [82, 49, 12, 0],
   [84, 73, 34, 0],
   [88, 70, 33, 0],
   [100, 14, 18, 0],
   [100, 22, 10, 0],
   [100, 26, 6, 0]]

private theorem leaves56_6_8_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_8 = true := by
  decide +kernel

private def block56_6_8_9 : List (List Nat) :=
  [[100, 35, 66, 0],
   [100, 38, 66, 0],
   [100, 67, 34, 0],
   [100, 70, 34, 0],
   [104, 14, 17, 0],
   [112, 22, 9, 0]]

private theorem leaves56_6_8_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_9 = true := by
  decide +kernel

private def catalogue56_6_8 : List (List Nat) :=
  block56_6_8_0 ++ block56_6_8_1 ++ block56_6_8_2 ++ block56_6_8_3 ++ block56_6_8_4 ++ block56_6_8_5 ++ block56_6_8_6 ++ block56_6_8_7 ++ block56_6_8_8 ++ block56_6_8_9

private theorem coverage56_6_8 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_8) [3, 3, 2, 0] = true := by
  decide +kernel

theorem width56_6_8 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_8 coverage56_6_8
  simp only [catalogue56_6_8, checkedLeaves_append, Bool.and_true, leaves56_6_8_0, leaves56_6_8_1, leaves56_6_8_2, leaves56_6_8_3, leaves56_6_8_4, leaves56_6_8_5, leaves56_6_8_6, leaves56_6_8_7, leaves56_6_8_8, leaves56_6_8_9]

private def catalogue56_6_9 : List (List Nat) :=
  []

private theorem coverage56_6_9 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_9) [4, 2, 2, 0] = true := by
  decide +kernel

theorem width56_6_9 :
    checkAt 56 6 packedCommon56 packedTouching56 [4, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_9 coverage56_6_9
  rfl

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedNumericDegreeFour -/

section

namespace Erdos151.Order67.TenResidueRooted

theorem check40 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 40 j packedCommon40 packedTouching40 = true := by
  decide +kernel

theorem check46 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 46 j packedCommon46 packedTouching46 = true := by
  decide +kernel

theorem check55 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 55 j packedCommon55 packedTouching55 = true := by
  decide +kernel

theorem check56 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 56 j packedCommon56 packedTouching56 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · apply checkOutside_of_profiles _ _ _ _ [[3, 3, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width56_1_0
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 2], [3, 2, 3, 1], [3, 3, 2, 1], [4, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_2_0, width56_2_1, width56_2_2, width56_2_3⟩
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 3], [2, 2, 3, 2], [2, 3, 2, 2], [3, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_3_0, width56_3_1, width56_3_2, width56_3_3⟩
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2], [2, 3, 1, 2], [3, 2, 2, 1], [3, 3, 1, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_4_0, width56_4_1, width56_4_2, width56_4_3⟩
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2], [2, 2, 3, 1], [2, 2, 4, 0], [2, 3, 2, 1], [2, 3, 3, 0], [2, 4, 2, 0], [3, 2, 2, 1], [3, 2, 3, 0], [3, 3, 2, 0], [4, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_6_0, width56_6_1, width56_6_2, width56_6_3, width56_6_4, width56_6_5, width56_6_6, width56_6_7, width56_6_8, width56_6_9⟩

private def catalogue57_6_0 : List (List Nat) :=
  []

private theorem coverage57_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon57 packedTouching57 (inCatalogue 4 catalogue57_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

private theorem width57_6_0 :
    checkAt 57 6 packedCommon57 packedTouching57 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue57_6_0 coverage57_6_0
  rfl

theorem check57 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 57 j packedCommon57 packedTouching57 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width57_6_0

private def catalogue63_2_0 : List (List Nat) :=
  []

private theorem coverage63_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_2_0) [3, 2, 2, 1] = true := by
  decide +kernel

private theorem width63_2_0 :
    checkAt 63 2 packedCommon63 packedTouching63 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_2_0 coverage63_2_0
  rfl

private def catalogue63_3_0 : List (List Nat) :=
  []

private theorem coverage63_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_3_0) [2, 2, 2, 2] = true := by
  decide +kernel

private theorem width63_3_0 :
    checkAt 63 3 packedCommon63 packedTouching63 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_3_0 coverage63_3_0
  rfl

private def catalogue63_6_0 : List (List Nat) :=
  []

private theorem coverage63_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_0) [2, 2, 2, 1] = true := by
  decide +kernel

private theorem width63_6_0 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_0 coverage63_6_0
  rfl

private def catalogue63_6_1 : List (List Nat) :=
  []

private theorem coverage63_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_1) [2, 2, 3, 0] = true := by
  decide +kernel

private theorem width63_6_1 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_1 coverage63_6_1
  rfl

private def catalogue63_6_2 : List (List Nat) :=
  []

private theorem coverage63_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_2) [2, 3, 2, 0] = true := by
  decide +kernel

private theorem width63_6_2 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_2 coverage63_6_2
  rfl

private def catalogue63_6_3 : List (List Nat) :=
  []

private theorem coverage63_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_3) [3, 2, 2, 0] = true := by
  decide +kernel

private theorem width63_6_3 :
    checkAt 63 6 packedCommon63 packedTouching63 [3, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_3 coverage63_6_3
  rfl

theorem check63 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 63 j packedCommon63 packedTouching63 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width63_2_0
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width63_3_0
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width63_6_0, width63_6_1, width63_6_2, width63_6_3⟩

private def catalogue70_6_0 : List (List Nat) :=
  []

private theorem coverage70_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon70 packedTouching70 (inCatalogue 4 catalogue70_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

private theorem width70_6_0 :
    checkAt 70 6 packedCommon70 packedTouching70 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue70_6_0 coverage70_6_0
  rfl

theorem check70 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 70 j packedCommon70 packedTouching70 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width70_6_0

private def catalogue76_2_0 : List (List Nat) :=
  []

private theorem coverage76_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_2_0) [3, 2, 2, 1] = true := by
  decide +kernel

private theorem width76_2_0 :
    checkAt 76 2 packedCommon76 packedTouching76 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_2_0 coverage76_2_0
  rfl

private def block76_3_0_0 : List (List Nat) :=
  [[12, 72, 48, 48],
   [18, 48, 72, 72],
   [48, 18, 72, 72],
   [48, 48, 12, 72],
   [48, 48, 72, 12],
   [48, 48, 72, 72],
   [72, 12, 48, 48],
   [72, 72, 18, 48]]

private theorem leaves76_3_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block76_3_0_0 = true := by
  decide +kernel

private def block76_3_0_1 : List (List Nat) :=
  [[72, 72, 48, 18],
   [72, 72, 48, 48]]

private theorem leaves76_3_0_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block76_3_0_1 = true := by
  decide +kernel

private def catalogue76_3_0 : List (List Nat) :=
  block76_3_0_0 ++ block76_3_0_1

private theorem coverage76_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_3_0) [2, 2, 2, 2] = true := by
  decide +kernel

private theorem width76_3_0 :
    checkAt 76 3 packedCommon76 packedTouching76 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_3_0 coverage76_3_0
  simp only [catalogue76_3_0, checkedLeaves_append, Bool.and_true, leaves76_3_0_0, leaves76_3_0_1]

private def catalogue76_6_0 : List (List Nat) :=
  []

private theorem coverage76_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_0) [2, 2, 2, 1] = true := by
  decide +kernel

private theorem width76_6_0 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_0 coverage76_6_0
  rfl

private def catalogue76_6_1 : List (List Nat) :=
  []

private theorem coverage76_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_1) [2, 2, 3, 0] = true := by
  decide +kernel

private theorem width76_6_1 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_1 coverage76_6_1
  rfl

private def catalogue76_6_2 : List (List Nat) :=
  []

private theorem coverage76_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_2) [2, 3, 2, 0] = true := by
  decide +kernel

private theorem width76_6_2 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_2 coverage76_6_2
  rfl

private def catalogue76_6_3 : List (List Nat) :=
  []

private theorem coverage76_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_3) [3, 2, 2, 0] = true := by
  decide +kernel

private theorem width76_6_3 :
    checkAt 76 6 packedCommon76 packedTouching76 [3, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_3 coverage76_6_3
  rfl

theorem check76 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 76 j packedCommon76 packedTouching76 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width76_2_0
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width76_3_0
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width76_6_0, width76_6_1, width76_6_2, width76_6_3⟩

private def catalogue88_6_0 : List (List Nat) :=
  []

private theorem coverage88_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon88 packedTouching88 (inCatalogue 4 catalogue88_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

private theorem width88_6_0 :
    checkAt 88 6 packedCommon88 packedTouching88 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue88_6_0 coverage88_6_0
  rfl

theorem check88 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 88 j packedCommon88 packedTouching88 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width88_6_0

end Erdos151.Order67.TenResidueRooted

end

/- Order67TenResidueRootedDegreeFour -/

section

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000 in
theorem checked_degree_four :
    CheckedRootPair 7 4 107 7 atlasLevel7Rows atlasLevel4Rows residualAtlasGood7 residualAtlasGood4 := by
  intro i j hi hj masks
  dsimp only
  intro model pairWidth exactCost
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth exactCost ⊢
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_40 (check40 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_46 (check46 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_55 (check55 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_56 (check56 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_57 (check57 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_63 (check63 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_70 (check70 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_76 (check76 j hj)
  · exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_88 (check88 j hj)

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

theorem decodedSide4 (h : ∀ G : SimpleGraph (Fin 4),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ ([18432, 26752, 18450, 27012, 27030, 30856] : List Nat), ∃ e : Equiv.Perm (Fin 4),
      ∀ u v, G.Adj u v ↔ c.testBit (4 * (e u).val + (e v).val) = true) :
    SideAtlas 4 7 atlasLevel4Rows residualAtlasGood4 := by
  apply decodeSideAtlas (codes := [18432, 26752, 18450, 27012, 27030, 30856]) h
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide +kernel⟩

theorem decodedSide7 (h : ∀ G : SimpleGraph (Fin 7),
    (∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False) → Gᶜ.CliqueFree 4 →
    ∃ c ∈ ([213598463197314, 222394556227714, 213598458889350, 124133888773254, 231260468301958, 124133886658698, 124064896160272, 196341618971672, 115096676868258] : List Nat), ∃ e : Equiv.Perm (Fin 7),
      ∀ u v, G.Adj u v ↔ c.testBit (7 * (e u).val + (e v).val) = true) :
    SideAtlas 7 107 atlasLevel7Rows residualAtlasGood7 := by
  apply decodeSideAtlas (codes := [213598463197314, 222394556227714, 213598458889350, 124133888773254, 231260468301958, 124133886658698, 124064896160272, 196341618971672, 115096676868258]) h
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨40, by decide, by decide +kernel⟩
  · exact ⟨46, by decide, by decide +kernel⟩
  · exact ⟨55, by decide, by decide +kernel⟩
  · exact ⟨56, by decide, by decide +kernel⟩
  · exact ⟨57, by decide, by decide +kernel⟩
  · exact ⟨63, by decide, by decide +kernel⟩
  · exact ⟨70, by decide, by decide +kernel⟩
  · exact ⟨76, by decide, by decide +kernel⟩
  · exact ⟨88, by decide, by decide +kernel⟩
end Erdos151.Order67

open Finset SimpleGraph Erdos151.Order67 Erdos151.Order67.TenResidueRooted

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro atlas B inst hG hGc hEdges v hv hmin
  have hc := physical_bare_endpoints_le_five hG hGc hEdges v hv (by decide) hmin (decodedSide7 (atlas 7 (Or.inr rfl))) (decodedSide4 (atlas 4 (Or.inl rfl))) checked_degree_four
  refine (le_of_eq ?_).trans hc
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)
