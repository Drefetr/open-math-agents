import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite

/-! Generic outer induction step for a triangle-free graph atlas. The only
atlas-specific input is a finite representative list and a one-vertex
insertion cover for every representative and every independent new-neighbor
mask. No generated table is referenced here. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- A simple graph is triangle-free when it has no cyclic triple of edges. -/
def AtlasTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- The induced graph on the first `n` vertices of `Fin (n+1)`. -/
def deleteLastGraph {n : Nat} (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) where
  Adj i j := G.Adj (Fin.castSucc i) (Fin.castSucc j)
  symm := ⟨fun i j h => G.adj_symm h⟩
  loopless := ⟨fun i => G.irrefl⟩

/-- Neighbors of the last vertex, pulled back along `Fin.castSucc`. -/
noncomputable def lastNeighborMask {n : Nat} (G : SimpleGraph (Fin (n + 1))) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => G.Adj (Fin.castSucc i) (Fin.last n)

private def insertLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

/-- Attach a new last vertex to exactly the independent mask `M`. -/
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

/-- The finite-mask formulation of independence used by insertion covers. -/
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

/-- Every triangle-free graph on `Fin (n+1)` is isomorphic to a next
representative, assuming (1) every triangle-free `n`-vertex base is covered
by the current representatives and (2) every representative and independent
last-neighbor mask has a checked insertion representative. -/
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

/-- The last vertex is a minimum-degree vertex of the graph. -/
def AtlasLastMinimumDegree {n : Nat} (G : SimpleGraph (Fin (n + 1))) : Prop :=
  ∀ a, Nat.card ↥(G.neighborSet (Fin.last n)) ≤ Nat.card ↥(G.neighborSet a)

private theorem atlasNeighborCard_iso {V W : Type*} {G : SimpleGraph V} {R : SimpleGraph W}
    (f : G ≃g R) (a : V) : Nat.card ↥(R.neighborSet (f a)) = Nat.card ↥(G.neighborSet a) :=
  Nat.card_congr (f.mapNeighborSet a).symm

open Classical in
/-- An insertion atlas is complete if it checks only insertions whose new
vertex has minimum degree. Relabeling supplies such a last vertex first. -/
theorem triangle_free_atlas_coverage_step_of_minimum_degree {n : Nat}
    (representatives : List (SimpleGraph (Fin n)))
    (nextRepresentatives : List (SimpleGraph (Fin (n + 1))))
    (hBase : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B →
      ∃ R, R ∈ representatives ∧ Nonempty (B ≃g R))
    (hInsert : ∀ R, R ∈ representatives → ∀ M : Finset (Fin n),
      AtlasIndependentMask R M → AtlasLastMinimumDegree (insertLastGraph R M) →
      ∃ Q, Q ∈ nextRepresentatives ∧ Nonempty (insertLastGraph R M ≃g Q))
    (G : SimpleGraph (Fin (n + 1))) (hG : AtlasTriangleFree G) :
    ∃ Q, Q ∈ nextRepresentatives ∧ Nonempty (G ≃g Q) := by
  obtain ⟨r, _, hMin⟩ := Finset.exists_min_image (univ : Finset (Fin (n + 1)))
    (fun v => Nat.card ↥(G.neighborSet v)) univ_nonempty
  let π := Equiv.swap (Fin.last n) r
  let S := SimpleGraph.comap π G
  let e : S ≃g G := { toEquiv := π, map_rel_iff' := Iff.rfl }
  have hSTriangle : AtlasTriangleFree S := by
    intro a b c hab hbc hca
    exact hG (e a) (e b) (e c) (e.map_rel_iff.mpr hab) (e.map_rel_iff.mpr hbc) (e.map_rel_iff.mpr hca)
  have hLast : e (Fin.last n) = r := by
    change π (Fin.last n) = r
    exact Equiv.swap_apply_left _ _
  have hSMin : AtlasLastMinimumDegree S := by
    intro a
    rw [← atlasNeighborCard_iso e (Fin.last n), ← atlasNeighborCard_iso e a, hLast]
    exact hMin _ (mem_univ _)
  let B := deleteLastGraph S
  let M := lastNeighborMask S
  obtain ⟨R, hR, ⟨f⟩⟩ := hBase B (deleteLast_triangleFree hSTriangle)
  let M' := transportLastMask f M
  have hM : AtlasIndependentMask B M := lastNeighborMask_independent hSTriangle
  have hM' : AtlasIndependentMask R M' := by
    intro i hi j hj hEdge
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    exact hM a ha b hb (f.map_rel_iff.mp hEdge)
  have hGraphEq : S = insertLastGraph B M := graph_eq_insertLast S
  let g := liftLastGraphIso f M
  have hFixed : g (Fin.last n) = Fin.last n := by simp [g, liftLastGraphIso, liftLastEquiv]
  have hBefore : AtlasLastMinimumDegree (insertLastGraph B M) := hGraphEq ▸ hSMin
  have hAfter : AtlasLastMinimumDegree (insertLastGraph R M') := by
    intro a
    have hAt := atlasNeighborCard_iso g (g.symm a)
    rw [g.apply_symm_apply] at hAt
    rw [← hFixed, atlasNeighborCard_iso g (Fin.last n), hAt]
    exact hBefore (g.symm a)
  obtain ⟨Q, hQ, ⟨k⟩⟩ := hInsert R hR M' hM' hAfter
  have hStart : S ≃g insertLastGraph B M := by
    refine { toEquiv := Equiv.refl _, map_rel_iff' := ?_ }
    intro i j
    simp [hGraphEq]
  exact ⟨Q, hQ, ⟨e.symm.trans (hStart.trans (g.trans k))⟩⟩

end Erdos151.Order67
