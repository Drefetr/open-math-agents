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

/- Order67ResidualDensityRootAtlas -/

section

namespace Erdos151.Order67

open SimpleGraph

private def ramseyInsertionCheck (n m : Nat) (parent : Array Nat) (targets : Array (Array Nat))
    (good : List Nat) (code : Nat) (row : Array Nat) : Bool :=
  let G := atlasGraphOfRows (n := n) parent
  let M := atlasMaskOfNat n code
  if !atlasIndependentCheck G M then true else
  if row.size = 1 then
    let S := atlasMaskOfNat (n+1) (row[0]?.getD 0)
    decide (S.card = 4) && atlasIndependentCheck (atlasInsertGraph G M) S
  else
    let j := atlasPackedChild row
    decide (j < m ∧ j ∈ good ∧ atlasPackedMask row = code) &&
      atlasPackedNatIsoCheck n parent (targets[j]?.getD #[]) row

private theorem ramseyInsertionCheck_sound {n m : Nat} (parent : Array Nat)
    (targets : Array (Array Nat)) (good : List Nat) (entries : Array (Array Nat))
    (checked : ∀ c : Fin (2^n), ramseyInsertionCheck n m parent targets good c (entries[c.val]?.getD #[]) = true)
    (M : Finset (Fin n)) (hind : AtlasIndependentMask (atlasGraphOfRows parent) M)
    (hfree : (insertLastGraph (atlasGraphOfRows parent) M)ᶜ.CliqueFree 4) :
    ∃ j : Fin m, j.val ∈ good ∧ Nonempty (insertLastGraph (atlasGraphOfRows parent) M ≃g
      atlasGraphOfRows (n := n + 1) (targets[j.val]?.getD #[])) := by
  let c : Fin (2^n) := ⟨atlasFinsetCode M, atlasFinsetCode_lt M⟩
  let row := entries[c.val]?.getD #[]
  have h := checked c
  change ramseyInsertionCheck n m parent targets good c row = true at h
  have hm : atlasMaskOfNat n c = M := atlasMaskOfNat_finsetCode M
  have hi := (atlasIndependentCheck_true_iff _ _).mpr hind
  simp only [ramseyInsertionCheck, hm, hi, Bool.not_true, Bool.false_eq_true, if_false] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hw⟩ := h
    have hcard := of_decide_eq_true hc
    have hInd := (atlasIndependentCheck_true_iff _ _).mp hw
    have he := atlasInsertGraphIso (atlasGraphOfRows parent) M
    have hf := hfree.comap (SimpleGraph.Embedding.complEquiv he.toEmbedding).isContained
    exact False.elim (hf _ ⟨fun x hx y hy hxy =>
      (SimpleGraph.compl_adj _ _ _).mpr ⟨hxy, hInd x hx y hy⟩, hcard⟩)
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    obtain ⟨hlt, hmem, hcode⟩ := of_decide_eq_true hc
    have iso := atlasPackedNatIsoCheck_sound parent _ row hs
    rw [hcode, hm] at iso
    exact ⟨⟨_, hlt⟩, hmem, ⟨(atlasInsertGraphIso _ M).symm.trans iso.some⟩⟩

private theorem ramseyAtlasExtension {n N m : Nat}
    (source targets : Array (Array Nat)) (good next : List Nat)
    (entries : Nat → Array (Array Nat))
    (base : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin N, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := n) (source[i.val]?.getD #[])))
    (checked : ∀ i ∈ good, ∀ c : Fin (2^n),
      ramseyInsertionCheck n m (source[i]?.getD #[]) targets next c ((entries i)[c.val]?.getD #[]) = true)
    (G : SimpleGraph (Fin (n + 1))) (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ j : Fin m, j.val ∈ next ∧ Nonempty (G ≃g atlasGraphOfRows (n := n + 1) (targets[j.val]?.getD #[])) := by
  let ps := good.map fun i => atlasGraphOfRows (n := n) (source[i]?.getD #[])
  let cs := ((List.finRange m).filter fun j => decide (j.val ∈ next)).map fun j =>
    atlasGraphOfRows (n := n+1) (targets[j.val]?.getD #[])
  obtain ⟨Q,hQ,hIso⟩ := triangle_free_k4_complement_atlas_coverage_step ps cs
    (by
      intro B ht hf
      obtain ⟨i, hi, iso⟩ := base B ht hf
      exact ⟨_, List.mem_map.mpr ⟨i.val, hi, rfl⟩, iso⟩)
    (by
      intro R hR _ M hM hF
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
      obtain ⟨j, hj, iso⟩ := ramseyInsertionCheck_sound _ _ _ _ (checked i hi) M hM hF
      exact ⟨_, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hj⟩, rfl⟩, iso⟩)
    G hTri hFree
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hQ
  exact ⟨j, of_decide_eq_true (List.mem_filter.mp hj).2, hIso⟩


private def selectedGood3 : List Nat := [0, 1, 2]

private theorem selectedCover3 (G : SimpleGraph (Fin 3)) (hTri : AtlasTriangleFree G)
    (_ : Gᶜ.CliqueFree 4) : ∃ i : Fin 3, i.val ∈ selectedGood3 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 3) (atlasLevel3Rows[i.val]?.getD #[])) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover3 G hTri
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  exact ⟨i, by fin_cases i <;> decide, hIso⟩



def residualAtlasGood4 : List Nat := [1, 2, 3, 4, 5, 6]

private def ramseyEntries3 : Nat → Array (Array Nat)
  | 0 => #[#[15],#[1,1,2,0,1,3,1,2,0,3],#[2,1,0,2,1,3,0,2,1,3],#[3,2,1,2,0,3,2,0,1,3],#[4,1,0,1,2,3,0,1,2,3],#[5,2,1,0,2,3,1,0,2,3],#[6,2,0,1,2,3,0,1,2,3],#[7,6,0,1,2,3,0,1,2,3]]
  | 1 => #[#[0,1,0,2,3,1,0,3,1,2],#[1,3,0,2,3,1,0,3,1,2],#[2,2,0,3,1,2,0,2,3,1],#[3,4,0,3,1,2,0,2,3,1],#[4,2,0,1,3,2,0,1,3,2],#[5,4,0,1,3,2,0,1,3,2],#[],#[]]
  | 2 => #[#[0,2,1,2,3,0,3,0,1,2],#[1,4,3,0,2,1,1,3,2,0],#[2,4,0,3,2,1,0,3,2,1],#[3,5,0,3,1,2,0,2,3,1],#[4,6,0,1,3,2,0,1,3,2],#[],#[],#[]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked3_0 : ∀ c : Fin (2^3), ramseyInsertionCheck 3 7 (atlasLevel3Rows[0]?.getD #[]) atlasLevel4Rows residualAtlasGood4 c ((ramseyEntries3 0)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked3_1 : ∀ c : Fin (2^3), ramseyInsertionCheck 3 7 (atlasLevel3Rows[1]?.getD #[]) atlasLevel4Rows residualAtlasGood4 c ((ramseyEntries3 1)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked3_2 : ∀ c : Fin (2^3), ramseyInsertionCheck 3 7 (atlasLevel3Rows[2]?.getD #[]) atlasLevel4Rows residualAtlasGood4 c ((ramseyEntries3 2)[c.val]?.getD #[]) = true := by decide +kernel

private theorem ramseyAll3 (i : Nat) (hi : i ∈ selectedGood3) : ∀ c : Fin (2^3), ramseyInsertionCheck 3 7 (atlasLevel3Rows[i]?.getD #[]) atlasLevel4Rows residualAtlasGood4 c ((ramseyEntries3 i)[c.val]?.getD #[]) = true := by
  simp only [selectedGood3, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ramseyChecked3_0
  · exact ramseyChecked3_1
  · exact ramseyChecked3_2

theorem residual_atlas_cover_4 (G : SimpleGraph (Fin 4)) (hTri : AtlasTriangleFree G)
    (hFree : Gᶜ.CliqueFree 4) : ∃ i : Fin 7, i.val ∈ residualAtlasGood4 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])) :=
  ramseyAtlasExtension atlasLevel3Rows atlasLevel4Rows selectedGood3 residualAtlasGood4 ramseyEntries3
    selectedCover3 ramseyAll3 G hTri hFree

def residualAtlasGood5 : List Nat := [3, 4, 5, 7, 8, 9, 10, 11, 13]

private def ramseyEntries4 : Nat → Array (Array Nat)
  | 1 => #[#[23],#[1,3,1,0,3,4,2,1,0,4,2,3],#[2,3,0,1,3,4,2,0,1,4,2,3],#[3,7,2,3,0,1,4,2,3,0,1,4],#[27],#[5,4,1,0,4,2,3,1,0,3,4,2],#[6,4,0,1,4,2,3,0,1,3,4,2],#[7,10,1,2,3,0,4,3,0,1,2,4],
    #[23],#[9,4,1,0,2,4,3,1,0,2,4,3],#[10,4,0,1,2,4,3,0,1,2,4,3],#[11,10,1,2,0,3,4,2,0,1,3,4],#[],#[],#[],#[]]
  | 2 => #[#[23],#[1,7,0,2,3,4,1,0,4,1,2,3],#[2,4,0,4,1,3,2,0,2,4,3,1],#[3,8,0,4,1,3,2,0,2,4,3,1],#[4,4,0,1,4,3,2,0,1,4,3,2],#[5,8,0,1,4,3,2,0,1,4,3,2],#[6,5,0,1,4,2,3,0,1,3,4,2],#[7,11,0,2,3,1,4,0,3,1,2,4],
    #[23],#[9,10,0,1,2,4,3,0,1,2,4,3],#[],#[],#[],#[],#[],#[]]
  | 3 => #[#[0,3,1,2,3,4,0,4,0,1,2,3],#[1,7,4,2,0,1,3,2,3,1,4,0],#[2,7,2,4,0,1,3,2,3,0,4,1],#[],#[4,7,0,1,4,2,3,0,1,3,4,2],#[5,8,2,0,3,1,4,1,3,0,2,4],#[6,8,0,2,3,1,4,0,3,1,2,4],#[],
    #[8,7,0,1,2,4,3,0,1,2,4,3],#[9,8,2,0,1,3,4,1,2,0,3,4],#[10,8,0,2,1,3,4,0,2,1,3,4],#[],#[],#[],#[],#[]]
  | 4 => #[#[0,4,1,2,3,4,0,4,0,1,2,3],#[1,8,3,0,4,2,1,1,4,3,0,2],#[2,8,0,3,2,4,1,0,4,2,1,3],#[3,9,0,4,1,3,2,0,2,4,3,1],#[4,10,1,0,4,3,2,1,0,4,3,2],#[],#[6,11,0,1,4,2,3,0,1,3,4,2],#[],
    #[8,10,0,1,3,4,2,0,1,4,2,3],#[9,11,1,0,2,4,3,1,0,2,4,3],#[],#[],#[],#[],#[],#[]]
  | 5 => #[#[0,5,1,2,3,4,0,4,0,1,2,3],#[1,11,4,2,3,1,0,4,3,1,2,0],#[2,11,2,4,1,3,0,4,2,0,3,1],#[],#[4,11,2,1,4,3,0,4,1,0,3,2],#[],#[6,13,0,3,4,1,2,0,3,4,1,2],#[],
    #[8,11,1,2,3,4,0,4,0,1,2,3],#[9,13,3,0,1,4,2,1,2,4,0,3],#[],#[],#[],#[],#[],#[]]
  | 6 => #[#[23],#[1,10,3,1,2,4,0,4,1,2,0,3],#[2,10,1,3,2,4,0,4,0,2,1,3],#[3,11,2,3,0,4,1,2,4,0,1,3],#[4,10,1,2,3,4,0,4,0,1,2,3],#[5,11,2,0,3,4,1,1,4,0,2,3],#[6,11,0,2,3,4,1,0,4,1,2,3],#[7,13,0,1,2,3,4,0,1,2,3,4],
    #[23],#[],#[],#[],#[],#[],#[],#[]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_1 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[1]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 1)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_2 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[2]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 2)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_3 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[3]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 3)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_4 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[4]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 4)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_5 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[5]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 5)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked4_6 : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[6]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 6)[c.val]?.getD #[]) = true := by decide +kernel

private theorem ramseyAll4 (i : Nat) (hi : i ∈ residualAtlasGood4) : ∀ c : Fin (2^4), ramseyInsertionCheck 4 14 (atlasLevel4Rows[i]?.getD #[]) atlasLevel5Rows residualAtlasGood5 c ((ramseyEntries4 i)[c.val]?.getD #[]) = true := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramseyChecked4_1
  · exact ramseyChecked4_2
  · exact ramseyChecked4_3
  · exact ramseyChecked4_4
  · exact ramseyChecked4_5
  · exact ramseyChecked4_6

theorem residual_atlas_cover_5 (G : SimpleGraph (Fin 5)) (hTri : AtlasTriangleFree G)
    (hFree : Gᶜ.CliqueFree 4) : ∃ i : Fin 14, i.val ∈ residualAtlasGood5 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])) :=
  ramseyAtlasExtension atlasLevel4Rows atlasLevel5Rows residualAtlasGood4 residualAtlasGood5 ramseyEntries4
    residual_atlas_cover_4 ramseyAll4 G hTri hFree

def residualAtlasGood6 : List Nat := [9, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

private def ramseyEntries5 : Nat → Array (Array Nat)
  | 3 => #[#[43],#[1,14,0,2,3,4,5,1,0,5,1,2,3,4],#[45],#[3,15,2,5,3,0,1,4,3,4,0,2,5,1],#[43],#[5,15,2,3,5,0,1,4,3,4,0,1,5,2],#[],#[],
    #[51],#[9,15,2,0,1,5,3,4,1,2,0,4,5,3],#[53],#[11,21,2,3,0,4,1,5,2,4,0,1,3,5],#[51],#[13,21,2,0,3,4,1,5,1,4,0,2,3,5],#[],#[],
    #[43],#[17,15,2,0,1,3,5,4,1,2,0,3,5,4],#[45],#[19,21,2,3,0,1,4,5,2,3,0,1,4,5],#[43],#[21,21,2,0,3,1,4,5,1,3,0,2,4,5],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 4 => #[#[39],#[1,15,0,2,3,4,5,1,0,5,1,2,3,4],#[45],#[3,19,0,4,1,5,3,2,0,2,5,4,1,3],#[51],#[5,19,0,1,4,3,5,2,0,1,5,3,2,4],#[6,9,0,1,5,2,4,3,0,1,3,5,4,2],#[7,33,0,3,4,1,2,5,0,3,4,1,2,5],
    #[39],#[9,21,0,2,1,5,4,3,0,2,1,5,4,3],#[],#[],#[51],#[13,28,0,1,2,5,3,4,0,1,2,4,5,3],#[],#[],
    #[39],#[17,21,0,1,2,4,5,3,0,1,2,5,3,4],#[45],#[19,28,0,2,1,3,5,4,0,2,1,3,5,4],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 5 => #[#[51],#[1,16,0,2,3,4,5,1,0,5,1,2,3,4],#[45],#[3,18,0,5,3,4,2,1,0,5,4,2,3,1],#[51],#[5,18,0,3,5,2,4,1,0,5,3,1,4,2],#[],#[],
    #[51],#[9,18,0,3,2,5,4,1,0,5,2,1,4,3],#[],#[],#[51],#[13,23,0,1,4,5,2,3,0,1,4,5,2,3],#[],#[],
    #[45],#[17,18,0,2,3,4,5,1,0,5,1,2,3,4],#[45],#[19,23,0,4,1,2,5,3,0,2,3,5,1,4],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 7 => #[#[45],#[46],#[45],#[],#[4,15,0,1,5,2,4,3,0,1,3,5,4,2],#[5,19,2,0,5,1,3,4,1,3,0,4,5,2],#[6,19,0,2,5,1,3,4,0,3,1,4,5,2],#[],
    #[8,15,0,1,2,5,4,3,0,1,2,5,4,3],#[9,19,2,0,1,5,3,4,1,2,0,4,5,3],#[10,19,0,2,1,5,3,4,0,2,1,4,5,3],#[],#[12,16,0,1,2,5,3,4,0,1,2,4,5,3],#[13,18,1,0,3,4,2,5,1,0,4,2,3,5],#[14,18,0,1,3,4,2,5,0,1,4,2,3,5],#[],
    #[45],#[46],#[45],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 8 => #[#[51],#[1,19,3,0,5,2,4,1,1,5,3,0,4,2],#[2,19,0,3,2,5,4,1,0,5,2,1,4,3],#[3,20,0,4,1,5,3,2,0,2,5,4,1,3],#[51],#[],#[6,33,0,2,5,1,3,4,0,3,1,4,5,2],#[],
    #[51],#[9,33,2,0,1,5,3,4,1,2,0,4,5,3],#[],#[],#[51],#[],#[],#[],
    #[16,21,0,1,3,4,5,2,0,1,5,2,3,4],#[17,18,2,0,3,1,5,4,1,3,0,2,5,4],#[18,18,0,2,1,3,5,4,0,2,1,3,5,4],#[19,31,0,2,1,3,5,4,0,2,1,3,5,4],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 9 => #[#[0,9,1,2,3,4,5,0,5,0,1,2,3,4],#[1,33,5,3,4,1,2,0,5,3,4,1,2,0],#[2,33,3,5,1,4,2,0,5,2,4,0,3,1],#[],#[4,33,3,1,5,2,4,0,5,1,3,0,4,2],#[],#[6,32,2,4,5,0,1,3,3,4,0,5,1,2],#[],
    #[8,33,1,3,2,5,4,0,5,0,2,1,4,3],#[9,32,4,2,0,5,1,3,2,4,1,5,0,3],#[],#[],#[12,32,0,1,4,5,2,3,0,1,4,5,2,3],#[],#[],#[],
    #[16,33,1,2,3,4,5,0,5,0,1,2,3,4],#[17,32,4,0,2,1,5,3,1,3,2,5,0,4],#[18,32,0,4,1,2,5,3,0,2,3,5,1,4],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 10 => #[#[39],#[46],#[2,21,0,4,2,3,5,1,0,5,2,3,1,4],#[3,33,2,3,0,4,5,1,2,5,0,1,3,4],#[4,21,0,2,4,3,5,1,0,5,1,3,2,4],#[5,33,2,0,3,4,5,1,1,5,0,2,3,4],#[6,18,0,3,4,1,5,2,0,3,5,1,2,4],#[7,32,0,2,3,1,5,4,0,3,1,2,5,4],
    #[39],#[],#[10,28,0,3,1,4,5,2,0,2,5,1,3,4],#[],#[12,28,0,1,3,4,5,2,0,1,5,2,3,4],#[],#[14,23,0,1,2,3,4,5,0,1,2,3,4,5],#[],
    #[39],#[46],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 11 => #[#[45],#[1,18,1,2,3,4,5,0,5,0,1,2,3,4],#[45],#[3,32,0,5,2,3,4,1,0,5,2,3,4,1],#[4,28,0,3,5,2,4,1,0,5,3,1,4,2],#[5,31,0,3,5,2,4,1,0,5,3,1,4,2],#[],#[],
    #[8,28,0,3,2,5,4,1,0,5,2,1,4,3],#[9,31,0,3,2,5,4,1,0,5,2,1,4,3],#[],#[],#[12,23,0,1,4,5,3,2,0,1,5,4,2,3],#[13,24,0,1,4,5,2,3,0,1,4,5,2,3],#[],#[],
    #[45],#[],#[45],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 13 => #[#[39],#[1,23,3,1,2,4,5,0,5,1,2,0,3,4],#[2,23,1,3,2,4,5,0,5,0,2,1,3,4],#[3,24,4,5,0,2,3,1,2,5,3,4,0,1],#[4,23,1,2,3,4,5,0,5,0,1,2,3,4],#[5,24,4,0,5,2,3,1,1,5,3,4,0,2],#[6,24,0,4,5,2,3,1,0,5,3,4,1,2],#[7,25,0,4,5,1,2,3,0,3,4,5,1,2],
    #[39],#[],#[],#[],#[],#[],#[],#[],
    #[39],#[],#[],#[],#[],#[],#[],#[],
    #[39],#[],#[],#[],#[],#[],#[],#[]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_3 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[3]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 3)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_4 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[4]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 4)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_5 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[5]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 5)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_7 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[7]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 7)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_8 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[8]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 8)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_9 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[9]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 9)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_10 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[10]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 10)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_11 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[11]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 11)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked5_13 : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[13]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 13)[c.val]?.getD #[]) = true := by decide +kernel

private theorem ramseyAll5 (i : Nat) (hi : i ∈ residualAtlasGood5) : ∀ c : Fin (2^5), ramseyInsertionCheck 5 38 (atlasLevel5Rows[i]?.getD #[]) atlasLevel6Rows residualAtlasGood6 c ((ramseyEntries5 i)[c.val]?.getD #[]) = true := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramseyChecked5_3
  · exact ramseyChecked5_4
  · exact ramseyChecked5_5
  · exact ramseyChecked5_7
  · exact ramseyChecked5_8
  · exact ramseyChecked5_9
  · exact ramseyChecked5_10
  · exact ramseyChecked5_11
  · exact ramseyChecked5_13

theorem residual_atlas_cover_6 (G : SimpleGraph (Fin 6)) (hTri : AtlasTriangleFree G)
    (hFree : Gᶜ.CliqueFree 4) : ∃ i : Fin 38, i.val ∈ residualAtlasGood6 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])) :=
  ramseyAtlasExtension atlasLevel5Rows atlasLevel6Rows residualAtlasGood5 residualAtlasGood6 ramseyEntries5
    residual_atlas_cover_5 ramseyAll5 G hTri hFree

def residualAtlasGood7 : List Nat := [40, 46, 55, 56, 57, 63, 70, 76, 88]

private def ramseyEntries6 : Nat → Array (Array Nat)
  | 9 => #[#[83],#[1,40,0,2,3,4,5,6,1,0,6,1,2,3,4,5],#[77],#[3,46,0,6,4,5,2,3,1,0,6,4,5,2,3,1],#[83],#[5,46,0,4,6,2,5,3,1,0,6,3,5,1,4,2],#[],#[],
    #[83],#[9,46,0,4,2,6,3,5,1,0,6,2,4,1,5,3],#[],#[],#[83],#[13,70,0,3,5,6,1,2,4,0,4,5,1,6,2,3],#[],#[],
    #[99],#[17,46,0,2,4,3,6,5,1,0,6,1,3,2,5,4],#[77],#[19,70,0,5,3,1,6,2,4,0,3,5,2,6,1,4],#[],#[],#[],#[],
    #[99],#[25,70,0,1,2,5,6,3,4,0,1,2,5,6,3,4],#[],#[],#[],#[],#[],#[],
    #[83],#[33,46,0,2,3,4,5,6,1,0,6,1,2,3,4,5],#[77],#[35,70,0,5,1,3,2,6,4,0,2,4,3,6,1,5],#[83],#[37,70,0,1,5,2,3,6,4,0,1,3,4,6,2,5],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 14 => #[#[85],#[86],#[85],#[],#[89],#[90],#[89],#[],
    #[85],#[86],#[85],#[],#[],#[],#[],#[],
    #[101],#[102],#[101],#[],#[105],#[106],#[105],#[],
    #[101],#[102],#[101],#[],#[],#[],#[],#[],
    #[85],#[86],#[85],#[],#[89],#[90],#[89],#[],
    #[85],#[86],#[85],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 15 => #[#[77],#[78],#[77],#[],#[89],#[90],#[89],#[],
    #[101],#[102],#[101],#[],#[12,40,0,1,2,6,3,5,4,0,1,2,4,6,5,3],#[13,46,1,0,4,5,2,3,6,1,0,4,5,2,3,6],#[14,46,0,1,4,5,2,3,6,0,1,4,5,2,3,6],#[],
    #[77],#[78],#[77],#[],#[],#[],#[],#[],
    #[101],#[102],#[101],#[],#[],#[],#[],#[],
    #[77],#[78],#[77],#[],#[89],#[90],#[89],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 16 => #[#[101],#[102],#[101],#[],#[89],#[90],#[89],#[],
    #[101],#[102],#[101],#[],#[],#[],#[],#[],
    #[101],#[102],#[101],#[],#[],#[],#[],#[],
    #[101],#[102],#[101],#[],#[],#[],#[],#[],
    #[89],#[90],#[89],#[],#[89],#[90],#[89],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 18 => #[#[101],#[90],#[101],#[],#[89],#[90],#[89],#[],
    #[101],#[9,57,0,1,4,6,3,5,2,0,1,6,4,2,5,3],#[101],#[],#[],#[],#[],#[],
    #[101],#[17,57,0,1,4,3,6,5,2,0,1,6,3,2,5,4],#[101],#[],#[],#[],#[],#[],
    #[101],#[25,63,0,1,2,5,6,4,3,0,1,2,6,5,3,4],#[101],#[],#[],#[],#[],#[],
    #[89],#[90],#[],#[],#[89],#[90],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 19 => #[#[83],#[102],#[89],#[3,55,0,4,1,6,3,5,2,0,2,6,4,1,5,3],#[83],#[],#[89],#[],
    #[83],#[102],#[],#[],#[83],#[],#[],#[],
    #[99],#[102],#[18,46,0,3,1,2,6,4,5,0,2,3,1,5,6,4],#[19,57,3,1,4,0,6,2,5,3,1,5,0,2,6,4],#[],#[],#[],#[],
    #[99],#[102],#[],#[],#[],#[],#[],#[],
    #[83],#[33,46,3,0,2,1,4,6,5,1,3,2,0,4,6,5],#[89],#[35,57,1,3,0,4,2,6,5,2,0,4,1,3,6,5],#[83],#[],#[89],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 20 => #[#[89],#[102],#[89],#[],#[89],#[],#[89],#[],
    #[102],#[102],#[],#[],#[12,88,0,1,5,6,2,3,4,0,1,4,5,6,2,3],#[],#[],#[],
    #[102],#[102],#[18,88,0,5,1,2,6,3,4,0,2,3,5,6,1,4],#[],#[],#[],#[],#[],
    #[102],#[102],#[],#[],#[],#[],#[],#[],
    #[89],#[33,88,5,0,2,1,3,6,4,1,3,2,4,6,0,5],#[89],#[],#[89],#[],#[89],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 21 => #[#[71],#[78],#[85],#[92],#[99],#[5,46,3,0,4,5,1,6,2,1,4,6,0,2,3,5],#[6,46,0,3,4,1,5,6,2,0,3,6,1,2,4,5],#[7,88,0,2,4,1,3,6,5,0,3,1,4,2,6,5],
    #[71],#[],#[85],#[],#[99],#[],#[14,70,0,2,3,4,1,5,6,0,4,1,2,3,5,6],#[],
    #[71],#[78],#[],#[],#[99],#[21,70,2,0,3,1,4,5,6,1,3,0,2,4,5,6],#[],#[],
    #[71],#[],#[],#[],#[99],#[],#[],#[],
    #[71],#[78],#[85],#[92],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 23 => #[#[71],#[78],#[113],#[3,63,0,4,2,3,5,6,1,0,6,2,3,1,4,5],#[113],#[5,63,0,2,4,3,5,6,1,0,6,1,3,2,4,5],#[113],#[7,56,0,5,6,1,3,4,2,0,3,6,4,5,1,2],
    #[71],#[],#[113],#[],#[113],#[],#[113],#[],
    #[71],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[71],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[71],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 24 => #[#[113],#[78],#[113],#[3,56,1,2,3,4,5,6,0,6,0,1,2,3,4,5],#[113],#[],#[113],#[],
    #[113],#[],#[113],#[],#[113],#[],#[113],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 25 => #[#[113],#[78],#[113],#[],#[113],#[],#[113],#[],
    #[113],#[],#[113],#[],#[113],#[],#[113],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[78],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 28 => #[#[71],#[90],#[101],#[3,57,1,2,3,4,5,6,0,6,0,1,2,3,4,5],#[75],#[90],#[6,70,0,2,5,3,4,6,1,0,6,1,3,4,2,5],#[7,76,2,0,5,1,6,3,4,1,3,0,5,6,2,4],
    #[71],#[9,70,2,0,3,5,6,4,1,1,6,0,2,5,3,4],#[101],#[11,76,0,2,1,5,3,6,4,0,2,1,4,6,3,5],#[],#[],#[],#[],
    #[71],#[],#[101],#[],#[],#[],#[],#[],
    #[71],#[],#[101],#[],#[],#[],#[],#[],
    #[71],#[90],#[],#[],#[75],#[90],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 31 => #[#[101],#[90],#[101],#[],#[90],#[90],#[6,76,1,3,4,2,5,6,0,6,0,3,1,2,4,5],#[],
    #[101],#[9,76,3,1,2,4,6,5,0,6,1,2,0,3,5,4],#[101],#[],#[],#[],#[],#[],
    #[101],#[],#[101],#[],#[],#[],#[],#[],
    #[101],#[],#[101],#[],#[],#[],#[],#[],
    #[90],#[90],#[],#[],#[90],#[90],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 32 => #[#[77],#[78],#[77],#[],#[4,70,1,2,4,3,5,6,0,6,0,1,3,2,4,5],#[5,76,3,0,5,2,6,4,1,1,6,3,0,5,2,4],#[6,76,0,3,5,2,4,6,1,0,6,3,1,4,2,5],#[],
    #[8,70,1,2,3,4,5,6,0,6,0,1,2,3,4,5],#[9,76,3,0,2,5,6,4,1,1,6,2,0,5,3,4],#[10,76,0,3,2,5,4,6,1,0,6,2,1,4,3,5],#[],#[12,63,0,1,5,6,3,4,2,0,1,6,4,5,2,3],#[13,56,1,0,5,6,3,2,4,1,0,5,4,6,2,3],#[14,56,0,1,5,6,2,3,4,0,1,4,5,6,2,3],#[],
    #[77],#[],#[77],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[77],#[78],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[77],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 33 => #[#[83],#[1,46,1,2,3,4,5,6,0,6,0,1,2,3,4,5],#[77],#[3,88,0,6,3,4,2,5,1,0,6,4,2,3,5,1],#[83],#[5,88,0,3,6,2,4,5,1,0,6,3,1,4,5,2],#[],#[],
    #[83],#[9,57,4,1,0,5,2,6,3,2,1,4,6,0,3,5],#[],#[],#[83],#[13,76,2,1,3,5,0,4,6,4,1,0,2,5,3,6],#[],#[],
    #[77],#[17,57,4,0,1,2,5,6,3,1,2,3,6,0,4,5],#[77],#[19,76,2,3,1,0,5,4,6,3,2,0,1,5,4,6],#[],#[],#[],#[],
    #[24,70,0,1,2,5,6,4,3,0,1,2,6,5,3,4],#[25,63,2,0,1,3,4,5,6,1,2,0,3,4,5,6],#[],#[],#[],#[],#[],#[],
    #[83],#[],#[77],#[],#[83],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_9 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[9]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 9)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_14 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[14]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 14)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_15 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[15]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 15)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_16 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[16]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 16)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_18 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[18]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 18)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_19 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[19]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 19)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_20 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[20]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 20)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_21 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[21]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 21)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_23 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[23]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 23)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_24 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[24]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 24)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_25 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[25]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 25)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_28 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[28]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 28)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_31 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[31]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 31)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_32 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[32]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 32)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked6_33 : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[33]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 33)[c.val]?.getD #[]) = true := by decide +kernel

private theorem ramseyAll6 (i : Nat) (hi : i ∈ residualAtlasGood6) : ∀ c : Fin (2^6), ramseyInsertionCheck 6 107 (atlasLevel6Rows[i]?.getD #[]) atlasLevel7Rows residualAtlasGood7 c ((ramseyEntries6 i)[c.val]?.getD #[]) = true := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramseyChecked6_9
  · exact ramseyChecked6_14
  · exact ramseyChecked6_15
  · exact ramseyChecked6_16
  · exact ramseyChecked6_18
  · exact ramseyChecked6_19
  · exact ramseyChecked6_20
  · exact ramseyChecked6_21
  · exact ramseyChecked6_23
  · exact ramseyChecked6_24
  · exact ramseyChecked6_25
  · exact ramseyChecked6_28
  · exact ramseyChecked6_31
  · exact ramseyChecked6_32
  · exact ramseyChecked6_33

theorem residual_atlas_cover_7 (G : SimpleGraph (Fin 7)) (hTri : AtlasTriangleFree G)
    (hFree : Gᶜ.CliqueFree 4) : ∃ i : Fin 107, i.val ∈ residualAtlasGood7 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])) :=
  ramseyAtlasExtension atlasLevel6Rows atlasLevel7Rows residualAtlasGood6 residualAtlasGood7 ramseyEntries6
    residual_atlas_cover_6 ramseyAll6 G hTri hFree

def residualAtlasGood8 : List Nat := [211, 215, 243]

private def ramseyEntries7 : Nat → Array (Array Nat)
  | 40 => #[#[165],#[166],#[165],#[],#[153],#[154],#[153],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[197],#[198],#[197],#[],#[153],#[154],#[153],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[197],#[198],#[197],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[165],#[166],#[165],#[],#[153],#[154],#[153],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 46 => #[#[165],#[166],#[165],#[],#[153],#[154],#[153],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[165],#[166],#[165],#[],#[],#[],#[],#[],
    #[197],#[154],#[197],#[],#[153],#[154],#[153],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[197],#[49,243,0,1,2,3,6,7,5,4,0,1,2,3,7,6,4,5],#[197],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[165],#[166],#[],#[],#[153],#[154],#[],#[],
    #[165],#[166],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 55 => #[#[153],#[166],#[153],#[],#[153],#[],#[153],#[],
    #[177],#[166],#[],#[],#[177],#[],#[],#[],
    #[201],#[166],#[201],#[],#[],#[],#[],#[],
    #[166],#[166],#[],#[],#[],#[],#[],#[],
    #[153],#[198],#[153],#[],#[153],#[],#[153],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[201],#[198],#[201],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[153],#[166],#[153],#[],#[153],#[],#[153],#[],
    #[177],#[166],#[],#[],#[177],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 56 => #[#[153],#[226],#[153],#[],#[153],#[],#[153],#[],
    #[225],#[226],#[],#[],#[225],#[],#[],#[],
    #[225],#[226],#[],#[],#[225],#[],#[],#[],
    #[225],#[226],#[],#[],#[225],#[],#[],#[],
    #[153],#[156],#[153],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[153],#[156],#[153],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[153],#[156],#[153],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 57 => #[#[201],#[142],#[201],#[],#[201],#[],#[201],#[],
    #[177],#[150],#[177],#[],#[177],#[],#[177],#[],
    #[201],#[142],#[201],#[],#[201],#[],#[201],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[201],#[142],#[],#[],#[201],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[201],#[142],#[],#[],#[201],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[177],#[142],#[177],#[],#[],#[],#[],#[],
    #[177],#[150],#[177],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 63 => #[#[149],#[142],#[149],#[],#[225],#[226],#[225],#[],
    #[149],#[],#[149],#[],#[225],#[],#[225],#[],
    #[225],#[142],#[],#[],#[225],#[226],#[],#[],
    #[225],#[],#[],#[],#[225],#[],#[],#[],
    #[149],#[142],#[149],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[149],#[142],#[149],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[149],#[142],#[149],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 70 => #[#[139],#[154],#[141],#[156],#[139],#[154],#[],#[],
    #[195],#[9,243,0,2,3,5,4,6,7,1,0,7,1,2,4,3,5,6],#[165],#[11,211,0,5,1,7,2,6,4,3,0,2,4,7,6,1,5,3],#[195],#[13,211,0,1,5,7,2,4,6,3,0,1,4,7,5,2,6,3],#[],#[],
    #[139],#[],#[141],#[],#[139],#[],#[],#[],
    #[195],#[],#[165],#[],#[195],#[],#[],#[],
    #[139],#[154],#[],#[],#[139],#[154],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[139],#[154],#[141],#[156],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[139],#[154],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 76 => #[#[135],#[210],#[165],#[172],#[195],#[210],#[6,211,0,4,5,2,3,7,6,1,0,7,3,4,1,2,6,5],#[7,215,0,4,5,2,3,7,6,1,0,7,3,4,1,2,6,5],
    #[135],#[],#[],#[],#[195],#[],#[],#[],
    #[135],#[],#[165],#[],#[],#[],#[],#[],
    #[135],#[],#[],#[],#[],#[],#[],#[],
    #[135],#[210],#[],#[],#[195],#[210],#[],#[],
    #[135],#[],#[],#[],#[195],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[135],#[172],#[165],#[172],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[135],#[],#[165],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | 88 => #[#[149],#[150],#[149],#[],#[153],#[154],#[153],#[],
    #[149],#[150],#[149],#[],#[],#[],#[],#[],
    #[197],#[170],#[197],#[],#[170],#[170],#[22,211,0,2,5,1,7,3,4,6,0,3,1,5,6,2,7,4],#[],
    #[197],#[25,211,2,0,1,5,7,4,3,6,1,2,0,6,5,3,7,4],#[197],#[],#[],#[],#[],#[],
    #[149],#[],#[149],#[],#[],#[],#[],#[],
    #[149],#[],#[149],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[149],#[150],#[],#[],#[153],#[154],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[149],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[],
    #[],#[],#[],#[],#[],#[],#[],#[]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_40 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[40]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 40)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_46 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[46]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 46)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_55 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[55]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 55)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_56 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[56]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 56)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_57 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[57]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 57)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_63 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[63]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 63)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_70 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[70]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 70)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_76 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[76]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 76)[c.val]?.getD #[]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ramseyChecked7_88 : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[88]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 88)[c.val]?.getD #[]) = true := by decide +kernel

private theorem ramseyAll7 (i : Nat) (hi : i ∈ residualAtlasGood7) : ∀ c : Fin (2^7), ramseyInsertionCheck 7 410 (atlasLevel7Rows[i]?.getD #[]) atlasLevel8Rows residualAtlasGood8 c ((ramseyEntries7 i)[c.val]?.getD #[]) = true := by
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramseyChecked7_40
  · exact ramseyChecked7_46
  · exact ramseyChecked7_55
  · exact ramseyChecked7_56
  · exact ramseyChecked7_57
  · exact ramseyChecked7_63
  · exact ramseyChecked7_70
  · exact ramseyChecked7_76
  · exact ramseyChecked7_88

theorem residual_atlas_cover_8 (G : SimpleGraph (Fin 8)) (hTri : AtlasTriangleFree G)
    (hFree : Gᶜ.CliqueFree 4) : ∃ i : Fin 410, i.val ∈ residualAtlasGood8 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])) :=
  ramseyAtlasExtension atlasLevel7Rows atlasLevel8Rows residualAtlasGood7 residualAtlasGood8 ramseyEntries7
    residual_atlas_cover_7 ramseyAll7 G hTri hFree

end Erdos151.Order67

end


namespace Erdos151.Order67
open SimpleGraph

private def sideRowMajorMask (n : Nat) (rows : Array Nat) : Nat :=
  (List.range n).foldl (fun c i => c + (rows[i]?.getD 0) * 2^(n*i)) 0

theorem encodeSideAtlas {n m : Nat} {rows : Array (Array Nat)} {good codes : List Nat}
    (hc : ∀ G : SimpleGraph (Fin n), AtlasTriangleFree G → Gᶜ.CliqueFree 4 →
      ∃ ix : Fin m, ix.val ∈ good ∧ Nonempty (G ≃g atlasGraphOfRows (n := n) (rows[ix.val]?.getD #[])))
    (hx : ∀ ix : Fin m, ix.val ∈ good →
      let rs := rows[ix.val]?.getD #[]
      sideRowMajorMask n rs ∈ codes ∧ ∀ u v : Fin n,
        decide ((atlasGraphOfRows (n := n) rs).Adj u v) =
          (sideRowMajorMask n rs).testBit (n * u.val + v.val))
    (G : SimpleGraph (Fin n)) (ht : AtlasTriangleFree G) (hi : Gᶜ.CliqueFree 4) :
    ∃ c ∈ codes, ∃ e : Equiv.Perm (Fin n),
      ∀ u v, G.Adj u v ↔ c.testBit (n * (e u).val + (e v).val) = true := by
  obtain ⟨ix, hg, ⟨f⟩⟩ := hc G ht hi
  obtain ⟨hm, hbits⟩ := hx ix hg
  refine ⟨_, hm, f.toEquiv, ?_⟩
  intro u v
  change G.Adj u v ↔ (sideRowMajorMask n (rows[ix.val]?.getD #[])).testBit
    (n * (f u).val + (f v).val) = true
  rw [← hbits (f u) (f v), decide_eq_true_eq]
  exact f.map_rel_iff.symm

end Erdos151.Order67
open SimpleGraph Erdos151.Order67

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  rintro n (rfl | rfl | rfl) G hTri hFree
  · apply encodeSideAtlas (codes := [18432, 26752, 18450, 27012, 27030, 30856]) residual_atlas_cover_4 _ G hTri hFree
    decide +kernel
  · apply encodeSideAtlas (codes := [213598463197314, 222394556227714, 213598458889350, 124133888773254, 231260468301958, 124133886658698, 124064896160272, 196341618971672, 115096676868258]) residual_atlas_cover_7 _ G hTri hFree
    decide +kernel
  · apply encodeSideAtlas (codes := [6387312113610731532, 6387312113610731790, 4050076101316714770]) residual_atlas_cover_8 _ G hTri hFree
    decide +kernel
