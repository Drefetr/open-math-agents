import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A Ramsey (4,4) graph on 12, 13, 14 or 15 vertices has at least 26, 33, 39
or 47 edges respectively. The atlas, cut tests and graph projections
are from the Erdos 151 research at 2f29de8bf80ba5b2a7b6725d17ae2d54b6bca278.
Deletion preserves the absence of independent four-sets. The insertion checks
therefore use every independent mask at the 46 eligible parents of orders zero
through seven. The 751 witnesses retain their original graph indices.
-/


/- Order67PackingArithmetic -/

section

namespace Erdos151.Order67

def tenAnchorResidualEdgeFloor : ℕ → ℕ
  | 0 | 1 | 2 | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | 10 => 13
  | 11 => 16
  | 12 => 23
  | 13 => 30
  | 14 => 35
  | 15 => 45
  | 16 => 56
  | 17 => 68
  | _ => 0

end Erdos151.Order67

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

theorem residual_sparse_attains_min_degree (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hSparse : 2 * G.edgeFinset.card < n * (n - 9 + 1)) :
    ∃ v, G.degree v = n - 9 := by
  by_contra! hMissing
  have h (v : Fin n) (hv : v ∈ (univ : Finset (Fin n))) : n - 9 + 1 ≤ G.degree v := by
    have hmin := residual_degree_at_least_order_sub_nine hG hGc v
    have hne := hMissing v
    omega
  have hsum := sum_le_sum h
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hsum
  omega

end Erdos151.Order67

end

/- Order67TenAnchorProfiles -/

section

namespace Erdos151.Order67

def tenAnchorCatalogueFloor : Nat → Nat
  | 10 => 14
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 41
  | 15 => 50
  | z => tenAnchorResidualEdgeFloor z

def tenAnchorProfileFloor : Nat → Nat
  | 14 => 39
  | 15 => 47
  | z => tenAnchorCatalogueFloor z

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

/- Order67RootMaskOrbit -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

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

theorem rootMaskCode_bound {n : Nat} (S : Finset (Fin n)) : rootMaskCode S < 2 ^ n := by
  simpa [rootMaskCode] using
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (j ∈ S))).isLt

end Erdos151.Order67

end

/- Order67TenAnchorDensity -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

def TenAnchorMidDensity : Prop :=
  ∀ (n : Nat), 12 ≤ n → n ≤ 15 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 4 → tenAnchorProfileFloor n ≤ G.edgeFinset.card

end Erdos151.Order67

end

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

/- Order67TriangleFreeAtlasEightLevel3 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel3Rows : Array (Array Nat) := #[
#[0, 0, 0],
#[0, 4, 2],
#[4, 4, 3]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel4 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel4Rows : Array (Array Nat) := #[
#[0, 0, 0, 0],
#[0, 0, 8, 4],
#[0, 8, 8, 6],
#[2, 1, 8, 4],
#[4, 8, 9, 6],
#[6, 9, 9, 6],
#[8, 8, 8, 7]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel5 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel5Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0],
#[0, 0, 0, 16, 8],
#[0, 0, 16, 16, 12],
#[0, 4, 2, 16, 8],
#[0, 8, 16, 18, 12],
#[0, 12, 18, 18, 12],
#[0, 16, 16, 16, 14],
#[2, 1, 16, 16, 12],
#[4, 8, 17, 18, 12],
#[6, 9, 17, 18, 12],
#[8, 16, 16, 17, 14],
#[16, 12, 18, 18, 13],
#[16, 16, 16, 16, 15],
#[24, 24, 24, 7, 7]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel6 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel6Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0, 0],
#[0, 0, 0, 0, 32, 16],
#[0, 0, 0, 32, 32, 24],
#[0, 0, 8, 4, 32, 16],
#[0, 0, 16, 32, 36, 24],
#[0, 0, 24, 36, 36, 24],
#[0, 0, 32, 32, 32, 28],
#[0, 4, 2, 32, 32, 24],
#[0, 8, 16, 34, 36, 24],
#[0, 12, 18, 34, 36, 24],
#[0, 16, 32, 32, 34, 28],
#[0, 32, 24, 36, 36, 26],
#[0, 32, 32, 32, 32, 30],
#[0, 48, 48, 48, 14, 14],
#[2, 1, 8, 4, 32, 16],
#[2, 1, 16, 32, 36, 24],
#[2, 1, 24, 36, 36, 24],
#[2, 1, 32, 32, 32, 28],
#[2, 33, 24, 36, 36, 26],
#[4, 8, 17, 34, 36, 24],
#[6, 9, 17, 34, 36, 24],
#[8, 16, 32, 33, 34, 28],
#[8, 32, 32, 17, 40, 22],
#[8, 48, 48, 49, 14, 14],
#[12, 48, 49, 49, 14, 14],
#[14, 49, 49, 49, 14, 14],
#[16, 16, 32, 32, 3, 12],
#[16, 16, 32, 32, 35, 28],
#[16, 32, 24, 36, 37, 26],
#[16, 32, 32, 32, 33, 30],
#[16, 32, 48, 48, 13, 14],
#[18, 33, 24, 36, 37, 26],
#[18, 33, 48, 48, 13, 14],
#[32, 12, 18, 34, 36, 25],
#[32, 32, 24, 36, 36, 27],
#[32, 32, 32, 32, 32, 31],
#[32, 48, 48, 48, 14, 15],
#[48, 48, 48, 48, 15, 15]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel7 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel7Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0, 0, 0],
#[0, 0, 0, 0, 0, 64, 32],
#[0, 0, 0, 0, 64, 64, 48],
#[0, 0, 0, 16, 8, 64, 32],
#[0, 0, 0, 32, 64, 72, 48],
#[0, 0, 0, 48, 72, 72, 48],
#[0, 0, 0, 64, 64, 64, 56],
#[0, 0, 8, 4, 64, 64, 48],
#[0, 0, 16, 32, 68, 72, 48],
#[0, 0, 24, 36, 68, 72, 48],
#[0, 0, 32, 64, 64, 68, 56],
#[0, 0, 64, 48, 72, 72, 52],
#[0, 0, 64, 64, 64, 64, 60],
#[0, 0, 96, 96, 96, 28, 28],
#[0, 4, 2, 16, 8, 64, 32],
#[0, 4, 2, 32, 64, 72, 48],
#[0, 4, 2, 48, 72, 72, 48],
#[0, 4, 2, 64, 64, 64, 56],
#[0, 4, 66, 48, 72, 72, 52],
#[0, 8, 16, 34, 68, 72, 48],
#[0, 12, 18, 34, 68, 72, 48],
#[0, 16, 32, 64, 66, 68, 56],
#[0, 16, 64, 64, 34, 80, 44],
#[0, 16, 96, 96, 98, 28, 28],
#[0, 24, 96, 98, 98, 28, 28],
#[0, 28, 98, 98, 98, 28, 28],
#[0, 32, 32, 64, 64, 6, 24],
#[0, 32, 32, 64, 64, 70, 56],
#[0, 32, 64, 48, 72, 74, 52],
#[0, 32, 64, 64, 64, 66, 60],
#[0, 32, 64, 96, 96, 26, 28],
#[0, 36, 66, 48, 72, 74, 52],
#[0, 36, 66, 96, 96, 26, 28],
#[0, 64, 24, 36, 68, 72, 50],
#[0, 64, 64, 48, 72, 72, 54],
#[0, 64, 64, 64, 64, 64, 62],
#[0, 64, 96, 96, 96, 28, 30],
#[0, 96, 96, 96, 96, 30, 30],
#[2, 1, 8, 4, 64, 64, 48],
#[2, 1, 16, 32, 68, 72, 48],
#[2, 1, 24, 36, 68, 72, 48],
#[2, 1, 32, 64, 64, 68, 56],
#[2, 1, 64, 48, 72, 72, 52],
#[2, 1, 64, 64, 64, 64, 60],
#[2, 1, 96, 96, 96, 28, 28],
#[2, 9, 48, 66, 68, 68, 56],
#[2, 65, 24, 36, 68, 72, 50],
#[2, 65, 48, 48, 76, 76, 50],
#[2, 65, 96, 96, 96, 28, 30],
#[4, 4, 3, 48, 72, 72, 48],
#[4, 8, 17, 34, 68, 72, 48],
#[4, 24, 97, 98, 98, 28, 28],
#[4, 32, 65, 48, 72, 74, 52],
#[4, 32, 65, 96, 96, 26, 28],
#[4, 64, 65, 48, 72, 72, 54],
#[6, 9, 17, 34, 68, 72, 48],
#[6, 25, 97, 98, 98, 28, 28],
#[6, 33, 65, 48, 72, 74, 52],
#[6, 33, 65, 96, 96, 26, 28],
#[8, 16, 32, 65, 66, 68, 56],
#[8, 16, 64, 33, 66, 72, 52],
#[8, 16, 96, 97, 98, 28, 28],
#[8, 64, 64, 17, 40, 80, 38],
#[10, 17, 96, 97, 98, 28, 28],
#[12, 48, 65, 65, 66, 66, 60],
#[16, 16, 32, 64, 3, 68, 40],
#[16, 32, 32, 64, 65, 70, 56],
#[16, 32, 64, 48, 73, 74, 52],
#[16, 32, 64, 64, 65, 66, 60],
#[16, 36, 66, 48, 73, 74, 52],
#[16, 36, 66, 96, 97, 26, 28],
#[16, 48, 96, 96, 67, 14, 28],
#[16, 64, 64, 64, 33, 80, 46],
#[16, 64, 96, 96, 97, 28, 30],
#[16, 96, 96, 96, 97, 30, 30],
#[24, 40, 48, 67, 69, 70, 56],
#[24, 40, 80, 67, 37, 82, 44],
#[24, 96, 96, 97, 97, 30, 30],
#[32, 32, 24, 68, 68, 67, 56],
#[32, 32, 64, 64, 64, 3, 28],
#[32, 32, 64, 64, 64, 67, 60],
#[32, 32, 64, 64, 96, 19, 28],
#[32, 64, 24, 36, 68, 73, 50],
#[32, 64, 40, 68, 96, 21, 26],
#[32, 64, 64, 48, 72, 73, 54],
#[32, 64, 64, 64, 64, 65, 62],
#[32, 64, 64, 96, 96, 25, 30],
#[32, 64, 96, 96, 96, 29, 30],
#[34, 65, 40, 68, 96, 21, 26],
#[34, 65, 80, 80, 44, 81, 46],
#[34, 65, 96, 96, 96, 29, 30],
#[64, 12, 18, 34, 68, 72, 49],
#[64, 36, 66, 96, 96, 26, 29],
#[64, 40, 48, 66, 68, 70, 57],
#[64, 48, 72, 52, 74, 74, 53],
#[64, 56, 56, 70, 70, 70, 57],
#[64, 64, 24, 36, 68, 72, 51],
#[64, 64, 48, 48, 76, 76, 51],
#[64, 64, 64, 48, 72, 72, 55],
#[64, 64, 64, 64, 64, 64, 63],
#[64, 64, 96, 96, 96, 28, 31],
#[64, 96, 96, 96, 96, 30, 31],
#[68, 72, 49, 50, 76, 76, 51],
#[80, 80, 96, 96, 35, 28, 15],
#[96, 28, 98, 98, 98, 29, 29],
#[96, 96, 96, 96, 96, 31, 31],
#[112, 112, 112, 112, 15, 15, 15]
]

end Erdos151.Order67

end

/- Order67TriangleFreeAtlasEightLevel8 -/

section

namespace Erdos151.Order67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def atlasLevel8Rows : Array (Array Nat) := #[
#[0, 0, 0, 0, 0, 0, 0, 0],
#[0, 0, 0, 0, 0, 0, 128, 64],
#[0, 0, 0, 0, 0, 128, 128, 96],
#[0, 0, 0, 0, 32, 16, 128, 64],
#[0, 0, 0, 0, 64, 128, 144, 96],
#[0, 0, 0, 0, 96, 144, 144, 96],
#[0, 0, 0, 0, 128, 128, 128, 112],
#[0, 0, 0, 16, 8, 128, 128, 96],
#[0, 0, 0, 32, 64, 136, 144, 96],
#[0, 0, 0, 48, 72, 136, 144, 96],
#[0, 0, 0, 64, 128, 128, 136, 112],
#[0, 0, 0, 128, 96, 144, 144, 104],
#[0, 0, 0, 128, 128, 128, 128, 120],
#[0, 0, 0, 192, 192, 192, 56, 56],
#[0, 0, 8, 4, 32, 16, 128, 64],
#[0, 0, 8, 4, 64, 128, 144, 96],
#[0, 0, 8, 4, 96, 144, 144, 96],
#[0, 0, 8, 4, 128, 128, 128, 112],
#[0, 0, 8, 132, 96, 144, 144, 104],
#[0, 0, 16, 32, 68, 136, 144, 96],
#[0, 0, 24, 36, 68, 136, 144, 96],
#[0, 0, 32, 64, 128, 132, 136, 112],
#[0, 0, 32, 128, 128, 68, 160, 88],
#[0, 0, 32, 192, 192, 196, 56, 56],
#[0, 0, 48, 192, 196, 196, 56, 56],
#[0, 0, 56, 196, 196, 196, 56, 56],
#[0, 0, 64, 64, 128, 128, 12, 48],
#[0, 0, 64, 64, 128, 128, 140, 112],
#[0, 0, 64, 128, 96, 144, 148, 104],
#[0, 0, 64, 128, 128, 128, 132, 120],
#[0, 0, 64, 128, 192, 192, 52, 56],
#[0, 0, 72, 132, 96, 144, 148, 104],
#[0, 0, 72, 132, 192, 192, 52, 56],
#[0, 0, 128, 48, 72, 136, 144, 100],
#[0, 0, 128, 128, 96, 144, 144, 108],
#[0, 0, 128, 128, 128, 128, 128, 124],
#[0, 0, 128, 192, 192, 192, 56, 60],
#[0, 0, 192, 192, 192, 192, 60, 60],
#[0, 4, 2, 16, 8, 128, 128, 96],
#[0, 4, 2, 32, 64, 136, 144, 96],
#[0, 4, 2, 48, 72, 136, 144, 96],
#[0, 4, 2, 64, 128, 128, 136, 112],
#[0, 4, 2, 128, 96, 144, 144, 104],
#[0, 4, 2, 128, 128, 128, 128, 120],
#[0, 4, 2, 192, 192, 192, 56, 56],
#[0, 4, 18, 96, 132, 136, 136, 112],
#[0, 4, 130, 48, 72, 136, 144, 100],
#[0, 4, 130, 96, 96, 152, 152, 100],
#[0, 4, 130, 192, 192, 192, 56, 60],
#[0, 8, 8, 6, 96, 144, 144, 96],
#[0, 8, 16, 34, 68, 136, 144, 96],
#[0, 8, 48, 194, 196, 196, 56, 56],
#[0, 8, 64, 130, 96, 144, 148, 104],
#[0, 8, 64, 130, 192, 192, 52, 56],
#[0, 8, 128, 130, 96, 144, 144, 108],
#[0, 12, 18, 34, 68, 136, 144, 96],
#[0, 12, 50, 194, 196, 196, 56, 56],
#[0, 12, 66, 130, 96, 144, 148, 104],
#[0, 12, 66, 130, 192, 192, 52, 56],
#[0, 16, 32, 64, 130, 132, 136, 112],
#[0, 16, 32, 128, 66, 132, 144, 104],
#[0, 16, 32, 192, 194, 196, 56, 56],
#[0, 16, 128, 128, 34, 80, 160, 76],
#[0, 20, 34, 192, 194, 196, 56, 56],
#[0, 24, 96, 130, 130, 132, 132, 120],
#[0, 32, 32, 64, 128, 6, 136, 80],
#[0, 32, 64, 64, 128, 130, 140, 112],
#[0, 32, 64, 128, 96, 146, 148, 104],
#[0, 32, 64, 128, 128, 130, 132, 120],
#[0, 32, 72, 132, 96, 146, 148, 104],
#[0, 32, 72, 132, 192, 194, 52, 56],
#[0, 32, 96, 192, 192, 134, 28, 56],
#[0, 32, 128, 128, 128, 66, 160, 92],
#[0, 32, 128, 192, 192, 194, 56, 60],
#[0, 32, 192, 192, 192, 194, 60, 60],
#[0, 48, 80, 96, 134, 138, 140, 112],
#[0, 48, 80, 160, 134, 74, 164, 88],
#[0, 48, 192, 192, 194, 194, 60, 60],
#[0, 64, 64, 48, 136, 136, 134, 112],
#[0, 64, 64, 128, 128, 128, 6, 56],
#[0, 64, 64, 128, 128, 128, 134, 120],
#[0, 64, 64, 128, 128, 192, 38, 56],
#[0, 64, 128, 48, 72, 136, 146, 100],
#[0, 64, 128, 80, 136, 192, 42, 52],
#[0, 64, 128, 128, 96, 144, 146, 108],
#[0, 64, 128, 128, 128, 128, 130, 124],
#[0, 64, 128, 128, 192, 192, 50, 60],
#[0, 64, 128, 192, 192, 192, 58, 60],
#[0, 68, 130, 80, 136, 192, 42, 52],
#[0, 68, 130, 160, 160, 88, 162, 92],
#[0, 68, 130, 192, 192, 192, 58, 60],
#[0, 128, 24, 36, 68, 136, 144, 98],
#[0, 128, 72, 132, 192, 192, 52, 58],
#[0, 128, 80, 96, 132, 136, 140, 114],
#[0, 128, 96, 144, 104, 148, 148, 106],
#[0, 128, 112, 112, 140, 140, 140, 114],
#[0, 128, 128, 48, 72, 136, 144, 102],
#[0, 128, 128, 96, 96, 152, 152, 102],
#[0, 128, 128, 128, 96, 144, 144, 110],
#[0, 128, 128, 128, 128, 128, 128, 126],
#[0, 128, 128, 192, 192, 192, 56, 62],
#[0, 128, 192, 192, 192, 192, 60, 62],
#[0, 136, 144, 98, 100, 152, 152, 102],
#[0, 160, 160, 192, 192, 70, 56, 30],
#[0, 192, 56, 196, 196, 196, 58, 58],
#[0, 192, 192, 192, 192, 192, 62, 62],
#[0, 224, 224, 224, 224, 30, 30, 30],
#[2, 1, 8, 4, 32, 16, 128, 64],
#[2, 1, 8, 4, 64, 128, 144, 96],
#[2, 1, 8, 4, 96, 144, 144, 96],
#[2, 1, 8, 4, 128, 128, 128, 112],
#[2, 1, 8, 132, 96, 144, 144, 104],
#[2, 1, 16, 32, 68, 136, 144, 96],
#[2, 1, 24, 36, 68, 136, 144, 96],
#[2, 1, 32, 64, 128, 132, 136, 112],
#[2, 1, 32, 128, 128, 68, 160, 88],
#[2, 1, 32, 192, 192, 196, 56, 56],
#[2, 1, 48, 192, 196, 196, 56, 56],
#[2, 1, 56, 196, 196, 196, 56, 56],
#[2, 1, 64, 64, 128, 128, 12, 48],
#[2, 1, 64, 64, 128, 128, 140, 112],
#[2, 1, 64, 128, 96, 144, 148, 104],
#[2, 1, 64, 128, 128, 128, 132, 120],
#[2, 1, 64, 128, 192, 192, 52, 56],
#[2, 1, 72, 132, 96, 144, 148, 104],
#[2, 1, 72, 132, 192, 192, 52, 56],
#[2, 1, 128, 48, 72, 136, 144, 100],
#[2, 1, 128, 128, 96, 144, 144, 108],
#[2, 1, 128, 128, 128, 128, 128, 124],
#[2, 1, 128, 192, 192, 192, 56, 60],
#[2, 1, 192, 192, 192, 192, 60, 60],
#[2, 5, 18, 96, 132, 136, 136, 112],
#[2, 5, 130, 96, 96, 152, 152, 100],
#[2, 5, 130, 192, 192, 192, 56, 60],
#[2, 9, 48, 194, 196, 196, 56, 56],
#[2, 13, 50, 194, 196, 196, 56, 56],
#[2, 17, 40, 68, 130, 132, 136, 112],
#[2, 33, 72, 132, 96, 146, 148, 104],
#[2, 33, 192, 192, 192, 194, 60, 60],
#[2, 65, 96, 160, 160, 28, 134, 88],
#[2, 129, 24, 36, 68, 136, 144, 98],
#[2, 129, 40, 68, 96, 148, 152, 98],
#[2, 129, 72, 132, 192, 192, 52, 58],
#[2, 129, 80, 96, 132, 136, 140, 114],
#[2, 129, 96, 144, 104, 148, 148, 106],
#[2, 129, 112, 112, 140, 140, 140, 114],
#[2, 129, 192, 192, 192, 192, 60, 62],
#[2, 193, 56, 196, 196, 196, 58, 58],
#[4, 4, 3, 48, 72, 136, 144, 96],
#[4, 4, 3, 192, 192, 192, 56, 56],
#[4, 8, 9, 6, 96, 144, 144, 96],
#[4, 8, 17, 34, 68, 136, 144, 96],
#[4, 8, 49, 194, 196, 196, 56, 56],
#[4, 8, 65, 130, 96, 144, 148, 104],
#[4, 8, 65, 130, 192, 192, 52, 56],
#[4, 8, 129, 130, 96, 144, 144, 108],
#[4, 16, 33, 192, 194, 196, 56, 56],
#[4, 32, 129, 192, 192, 194, 56, 60],
#[4, 64, 9, 132, 96, 144, 146, 104],
#[4, 64, 9, 132, 192, 192, 50, 56],
#[4, 64, 65, 48, 136, 136, 134, 112],
#[4, 64, 129, 48, 72, 136, 146, 100],
#[4, 64, 129, 80, 136, 192, 42, 52],
#[4, 64, 129, 192, 192, 192, 58, 60],
#[4, 128, 17, 96, 132, 136, 136, 114],
#[4, 128, 65, 160, 160, 88, 164, 90],
#[4, 128, 129, 48, 72, 136, 144, 102],
#[4, 128, 129, 96, 96, 152, 152, 102],
#[4, 128, 129, 192, 192, 192, 56, 62],
#[4, 136, 145, 98, 100, 152, 152, 102],
#[6, 9, 9, 6, 96, 144, 144, 96],
#[6, 9, 17, 34, 68, 136, 144, 96],
#[6, 9, 49, 194, 196, 196, 56, 56],
#[6, 9, 65, 130, 96, 144, 148, 104],
#[6, 9, 65, 130, 192, 192, 52, 56],
#[6, 17, 33, 192, 194, 196, 56, 56],
#[6, 65, 129, 80, 136, 192, 42, 52],
#[6, 65, 129, 160, 160, 88, 162, 92],
#[6, 65, 129, 192, 192, 192, 58, 60],
#[6, 129, 129, 96, 96, 152, 152, 102],
#[6, 129, 129, 192, 192, 192, 56, 62],
#[6, 137, 145, 98, 100, 152, 152, 102],
#[8, 8, 128, 3, 96, 144, 144, 100],
#[8, 16, 32, 65, 130, 132, 136, 112],
#[8, 16, 32, 193, 194, 196, 56, 56],
#[8, 16, 128, 33, 66, 136, 144, 100],
#[8, 16, 128, 33, 130, 72, 160, 84],
#[8, 20, 34, 193, 194, 196, 56, 56],
#[8, 24, 96, 131, 98, 148, 148, 104],
#[8, 32, 64, 129, 96, 146, 148, 104],
#[8, 32, 64, 129, 160, 82, 164, 88],
#[8, 48, 80, 97, 134, 138, 140, 112],
#[8, 48, 80, 161, 134, 74, 164, 88],
#[8, 48, 192, 193, 194, 194, 60, 60],
#[8, 64, 128, 129, 96, 144, 146, 108],
#[8, 64, 128, 129, 192, 192, 50, 60],
#[8, 80, 160, 49, 138, 76, 162, 84],
#[8, 128, 48, 193, 196, 196, 56, 58],
#[8, 128, 128, 17, 40, 80, 160, 70],
#[8, 128, 128, 65, 96, 144, 152, 102],
#[8, 128, 128, 65, 192, 192, 56, 54],
#[8, 128, 128, 129, 96, 144, 144, 110],
#[8, 128, 144, 97, 100, 152, 152, 102],
#[8, 192, 192, 49, 200, 200, 54, 54],
#[10, 17, 96, 129, 130, 132, 132, 120],
#[10, 129, 48, 193, 196, 196, 56, 58],
#[10, 129, 144, 97, 100, 152, 152, 102],
#[12, 20, 35, 193, 194, 196, 56, 56],
#[12, 48, 65, 65, 130, 130, 140, 112],
#[12, 48, 65, 129, 66, 130, 148, 104],
#[12, 48, 81, 97, 134, 138, 140, 112],
#[12, 48, 81, 161, 134, 74, 164, 88],
#[12, 48, 193, 193, 194, 194, 60, 60],
#[12, 192, 49, 193, 196, 196, 58, 58],
#[14, 49, 81, 97, 134, 138, 140, 112],
#[14, 49, 81, 161, 134, 74, 164, 88],
#[14, 49, 193, 193, 194, 194, 60, 60],
#[16, 16, 32, 64, 3, 132, 136, 96],
#[16, 16, 96, 96, 131, 140, 140, 112],
#[16, 32, 64, 64, 129, 130, 140, 112],
#[16, 32, 64, 128, 33, 18, 132, 72],
#[16, 32, 64, 128, 65, 130, 148, 104],
#[16, 32, 64, 128, 97, 146, 148, 104],
#[16, 32, 64, 128, 129, 130, 132, 120],
#[16, 32, 72, 132, 97, 146, 148, 104],
#[16, 32, 72, 132, 193, 194, 52, 56],
#[16, 32, 80, 96, 133, 138, 140, 112],
#[16, 32, 80, 160, 133, 74, 164, 88],
#[16, 32, 80, 192, 133, 194, 44, 56],
#[16, 32, 128, 128, 65, 130, 144, 108],
#[16, 32, 128, 192, 193, 194, 56, 60],
#[16, 32, 192, 192, 97, 146, 28, 44],
#[16, 32, 192, 192, 193, 194, 60, 60],
#[16, 64, 64, 128, 33, 144, 134, 104],
#[16, 64, 64, 128, 129, 192, 38, 56],
#[16, 68, 130, 160, 161, 88, 162, 92],
#[16, 80, 160, 160, 131, 76, 162, 92],
#[16, 128, 128, 96, 97, 152, 152, 102],
#[16, 128, 128, 128, 33, 80, 160, 78],
#[16, 144, 160, 160, 67, 76, 176, 78],
#[16, 160, 160, 192, 193, 70, 56, 30],
#[16, 224, 224, 224, 225, 30, 30, 30],
#[18, 33, 72, 132, 97, 146, 148, 104],
#[18, 33, 72, 132, 193, 194, 52, 56],
#[18, 33, 80, 96, 133, 138, 140, 112],
#[18, 33, 80, 160, 133, 74, 164, 88],
#[18, 33, 192, 192, 193, 194, 60, 60],
#[18, 65, 48, 160, 133, 76, 162, 88],
#[20, 40, 73, 134, 193, 194, 52, 56],
#[24, 224, 224, 225, 225, 30, 30, 30],
#[28, 224, 225, 225, 225, 30, 30, 30],
#[30, 225, 225, 225, 225, 30, 30, 30],
#[32, 12, 66, 130, 96, 145, 148, 104],
#[32, 12, 66, 130, 192, 193, 52, 56],
#[32, 32, 64, 64, 128, 131, 140, 112],
#[32, 32, 64, 80, 136, 131, 140, 112],
#[32, 32, 64, 128, 128, 3, 132, 88],
#[32, 32, 64, 192, 192, 131, 28, 56],
#[32, 32, 192, 192, 192, 131, 28, 60],
#[32, 32, 192, 192, 192, 195, 60, 60],
#[32, 36, 66, 80, 136, 131, 140, 112],
#[32, 36, 66, 192, 192, 131, 28, 56],
#[32, 48, 192, 192, 194, 195, 60, 60],
#[32, 64, 64, 128, 128, 129, 134, 120],
#[32, 64, 128, 48, 72, 137, 146, 100],
#[32, 64, 128, 96, 160, 25, 138, 84],
#[32, 64, 128, 128, 96, 145, 146, 108],
#[32, 64, 128, 128, 128, 65, 34, 28],
#[32, 64, 128, 128, 128, 65, 162, 92],
#[32, 64, 128, 128, 128, 129, 130, 124],
#[32, 64, 128, 128, 160, 81, 162, 92],
#[32, 64, 128, 192, 192, 193, 58, 60],
#[32, 68, 130, 80, 136, 193, 42, 52],
#[32, 68, 130, 96, 160, 25, 138, 84],
#[32, 68, 130, 96, 192, 137, 26, 52],
#[32, 68, 130, 192, 192, 193, 58, 60],
#[32, 96, 160, 192, 192, 7, 26, 28],
#[32, 96, 192, 192, 192, 131, 30, 60],
#[32, 128, 72, 132, 96, 145, 148, 106],
#[32, 128, 72, 132, 160, 81, 164, 90],
#[32, 128, 72, 132, 192, 193, 52, 58],
#[32, 128, 96, 192, 192, 133, 28, 58],
#[32, 128, 128, 128, 128, 65, 160, 94],
#[32, 128, 128, 192, 192, 193, 56, 62],
#[32, 128, 160, 192, 192, 69, 56, 30],
#[32, 128, 192, 192, 192, 193, 60, 62],
#[32, 192, 56, 196, 196, 197, 58, 58],
#[32, 192, 192, 192, 192, 193, 62, 62],
#[32, 192, 224, 224, 224, 29, 30, 30],
#[34, 129, 160, 192, 192, 69, 56, 30],
#[34, 129, 192, 192, 192, 193, 60, 62],
#[34, 193, 56, 196, 196, 197, 58, 58],
#[34, 193, 224, 224, 224, 29, 30, 30],
#[36, 72, 129, 130, 96, 145, 146, 108],
#[36, 72, 129, 130, 160, 81, 162, 92],
#[40, 48, 192, 193, 194, 195, 60, 60],
#[40, 72, 144, 131, 100, 145, 146, 108],
#[40, 136, 144, 67, 100, 145, 152, 102],
#[48, 48, 192, 192, 67, 131, 28, 44],
#[48, 48, 192, 192, 195, 195, 60, 60],
#[48, 80, 144, 96, 7, 137, 138, 100],
#[48, 80, 160, 192, 131, 69, 42, 28],
#[48, 80, 192, 192, 131, 193, 46, 60],
#[48, 136, 136, 70, 193, 193, 56, 54],
#[48, 192, 56, 196, 197, 197, 58, 58],
#[48, 192, 192, 192, 193, 193, 62, 62],
#[50, 193, 56, 196, 197, 197, 58, 58],
#[64, 12, 130, 130, 192, 192, 49, 60],
#[64, 24, 96, 130, 130, 132, 133, 120],
#[64, 36, 130, 192, 192, 194, 57, 60],
#[64, 64, 24, 36, 132, 136, 131, 112],
#[64, 64, 24, 132, 132, 192, 35, 56],
#[64, 64, 64, 128, 128, 128, 7, 56],
#[64, 64, 64, 128, 128, 128, 135, 120],
#[64, 64, 128, 48, 136, 136, 131, 116],
#[64, 64, 128, 128, 96, 144, 19, 44],
#[64, 64, 128, 128, 96, 144, 147, 108],
#[64, 64, 128, 128, 128, 128, 3, 60],
#[64, 64, 128, 128, 128, 128, 131, 124],
#[64, 64, 128, 128, 128, 192, 35, 60],
#[64, 64, 128, 128, 192, 192, 51, 60],
#[64, 64, 128, 160, 160, 88, 163, 92],
#[64, 68, 130, 160, 160, 88, 163, 92],
#[64, 128, 24, 36, 68, 136, 145, 98],
#[64, 128, 24, 68, 132, 192, 41, 50],
#[64, 128, 48, 192, 196, 196, 57, 58],
#[64, 128, 56, 196, 196, 196, 57, 58],
#[64, 128, 72, 132, 96, 144, 21, 42],
#[64, 128, 72, 132, 96, 144, 149, 106],
#[64, 128, 72, 132, 192, 192, 53, 58],
#[64, 128, 80, 160, 164, 88, 165, 90],
#[64, 128, 88, 164, 164, 88, 165, 90],
#[64, 128, 128, 48, 72, 136, 145, 102],
#[64, 128, 128, 80, 136, 192, 41, 54],
#[64, 128, 128, 128, 96, 144, 145, 110],
#[64, 128, 128, 128, 128, 128, 129, 126],
#[64, 128, 128, 128, 192, 192, 49, 62],
#[64, 128, 128, 192, 192, 192, 57, 62],
#[64, 128, 192, 192, 192, 192, 61, 62],
#[64, 136, 144, 98, 100, 152, 153, 102],
#[64, 136, 192, 50, 200, 200, 53, 54],
#[64, 160, 160, 192, 192, 70, 57, 30],
#[66, 129, 48, 48, 76, 140, 145, 98],
#[66, 129, 48, 192, 196, 196, 57, 58],
#[66, 129, 56, 196, 196, 196, 57, 58],
#[66, 129, 72, 132, 96, 144, 21, 42],
#[66, 129, 72, 132, 96, 144, 149, 106],
#[66, 129, 72, 132, 192, 192, 53, 58],
#[66, 129, 80, 160, 164, 88, 165, 90],
#[66, 129, 88, 164, 164, 88, 165, 90],
#[66, 129, 96, 160, 160, 28, 133, 90],
#[66, 129, 192, 192, 192, 192, 61, 62],
#[68, 136, 145, 98, 100, 152, 153, 102],
#[68, 192, 137, 52, 200, 200, 51, 54],
#[70, 137, 145, 98, 100, 152, 153, 102],
#[80, 80, 160, 160, 131, 76, 163, 92],
#[80, 144, 192, 192, 35, 208, 45, 46],
#[80, 160, 192, 192, 161, 82, 45, 30],
#[96, 136, 144, 50, 76, 137, 145, 102],
#[96, 160, 160, 192, 192, 7, 25, 30],
#[96, 160, 192, 224, 224, 27, 29, 30],
#[128, 12, 18, 34, 68, 136, 144, 97],
#[128, 12, 66, 130, 192, 192, 52, 57],
#[128, 12, 98, 146, 104, 148, 148, 105],
#[128, 20, 66, 96, 130, 136, 140, 113],
#[128, 20, 130, 96, 98, 152, 152, 101],
#[128, 24, 96, 130, 130, 132, 132, 121],
#[128, 36, 66, 144, 104, 146, 148, 105],
#[128, 48, 80, 96, 134, 138, 140, 113],
#[128, 48, 96, 144, 74, 134, 148, 105],
#[128, 48, 144, 160, 70, 74, 176, 77],
#[128, 48, 192, 192, 194, 194, 60, 61],
#[128, 68, 130, 160, 160, 88, 162, 93],
#[128, 68, 130, 192, 192, 192, 58, 61],
#[128, 72, 80, 130, 132, 192, 38, 57],
#[128, 80, 144, 160, 38, 88, 162, 77],
#[128, 128, 24, 36, 68, 136, 144, 99],
#[128, 128, 24, 100, 100, 152, 152, 99],
#[128, 128, 40, 68, 96, 148, 152, 99],
#[128, 128, 40, 68, 160, 84, 168, 83],
#[128, 128, 72, 132, 192, 192, 52, 59],
#[128, 128, 80, 96, 132, 136, 140, 115],
#[128, 128, 96, 96, 160, 28, 140, 83],
#[128, 128, 96, 144, 104, 148, 148, 107],
#[128, 128, 112, 112, 140, 140, 140, 115],
#[128, 128, 128, 48, 72, 72, 48, 7],
#[128, 128, 128, 48, 72, 72, 176, 71],
#[128, 128, 128, 48, 72, 136, 144, 103],
#[128, 128, 128, 96, 96, 152, 152, 103],
#[128, 128, 128, 128, 96, 144, 144, 111],
#[128, 128, 128, 128, 128, 128, 128, 127],
#[128, 128, 128, 192, 192, 192, 56, 63],
#[128, 128, 192, 192, 192, 192, 60, 63],
#[128, 132, 26, 100, 100, 152, 152, 99],
#[128, 136, 144, 98, 100, 152, 152, 103],
#[128, 160, 160, 192, 192, 70, 56, 31],
#[128, 192, 56, 196, 196, 196, 58, 59],
#[128, 192, 192, 192, 192, 192, 62, 63],
#[128, 224, 224, 224, 224, 30, 30, 31],
#[130, 21, 98, 112, 138, 140, 140, 113],
#[136, 144, 160, 49, 74, 76, 176, 71],
#[136, 192, 192, 49, 200, 200, 54, 55],
#[144, 144, 160, 160, 67, 76, 176, 79],
#[160, 160, 192, 192, 192, 67, 60, 31],
#[160, 192, 224, 224, 224, 29, 30, 31],
#[192, 192, 56, 196, 196, 196, 59, 59],
#[192, 192, 88, 164, 164, 88, 39, 27],
#[192, 192, 192, 192, 192, 192, 63, 63],
#[192, 224, 224, 224, 224, 30, 31, 31],
#[224, 224, 224, 224, 224, 31, 31, 31]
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

private def selectedParentCheck (n m i : Nat) (source target : Array (Array Nat))
    (entries : Array (Array Nat)) : Bool :=
  atlasParentRangeCoverageCheck (atlasGraphOfRows (n := n) (source[i]?.getD #[]))
      (entries.toList.map (atlasPackedMaskSet n)) &&
    entries.all fun row => atlasPackedNatIsoCheck n (source[i]?.getD #[])
      (target[(atlasPackedChild row) % m]?.getD #[]) row

private theorem selectedAtlasExtension {n N m : Nat}
    (source target : Array (Array Nat)) (good : List Nat)
    (entries : Nat → Array (Array Nat)) (hm : 0 < m)
    (base : ∀ B : SimpleGraph (Fin n), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin N, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := n) (source[i.val]?.getD #[])))
    (checked : ∀ i ∈ good, selectedParentCheck n m i source target (entries i) = true)
    (G : SimpleGraph (Fin (n + 1))) (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := n + 1) (m := m) target ∧ Nonempty (G ≃g Q) := by
  let parents := good.map fun i => atlasGraphOfRows (n := n) (source[i]?.getD #[])
  apply triangle_free_k4_complement_atlas_coverage_step parents
    (atlasGraphList (n := n + 1) (m := m) target) ?_ ?_ G hTri hFree
  · intro B hB hFreeB
    obtain ⟨i, hi, hIso⟩ := base B hB hFreeB
    exact ⟨_, List.mem_map.mpr ⟨i.val, hi, rfl⟩, hIso⟩
  · intro R hR _ mask hMask _
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
    have hCheck := checked i hi
    simp only [selectedParentCheck, Bool.and_eq_true] at hCheck
    apply atlasPackedNatParentInsertionCover
      (source[i]?.getD #[]) (entries i).toList
      (atlasGraphList (n := n + 1) (m := m) target)
      (fun row => target[(atlasPackedChild row) % m]?.getD #[])
      (by intro row _; exact atlasGraphOfTarget_mem target hm row)
      hCheck.1 ?_ mask hMask
    rw [List.forall_iff_forall_mem]
    intro row hrow
    exact (Array.all_eq_true_iff_forall_mem.mp hCheck.2) row (by simpa using hrow)

private def selectedGood3 : List Nat := [0, 1, 2]

private theorem selectedCover3 (G : SimpleGraph (Fin 3)) (hTri : AtlasTriangleFree G)
    (_ : Gᶜ.CliqueFree 4) : ∃ i : Fin 3, i.val ∈ selectedGood3 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 3) (atlasLevel3Rows[i.val]?.getD #[])) := by
  obtain ⟨Q, hQ, hIso⟩ := atlasEightCover3 G hTri
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  exact ⟨i, by fin_cases i <;> decide, hIso⟩


private abbrev AtlasFourWitness (rows : Array Nat) (n mask : Nat) : Prop :=
  atlasIndependentCheck (atlasGraphOfRows rows) (atlasMaskOfNat n mask) = true ∧
    (atlasMaskOfNat n mask).card = 4

private theorem atlas_cover_with_witnesses {n m : Nat} {G : SimpleGraph (Fin n)}
    (rows : Array (Array Nat)) (good : List Nat) (witnesses : Array Nat)
    (hWitness : ∀ i : Fin m, i.val ∉ good →
      AtlasFourWitness (rows[i.val]?.getD #[]) n (witnesses[i.val]?.getD 0))
    (hCover : ∃ Q, Q ∈ atlasGraphList (n := n) (m := m) rows ∧ Nonempty (G ≃g Q))
    (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin m, i.val ∈ good ∧ Nonempty (G ≃g atlasGraphOfRows (n := n) (rows[i.val]?.getD #[])) := by
  obtain ⟨Q, hQ, ⟨f⟩⟩ := hCover
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  refine ⟨i, ?_, ⟨f⟩⟩
  by_contra hi
  obtain ⟨hIndependent, hCard⟩ := hWitness i hi
  have hInd := (atlasIndependentCheck_true_iff _ _).mp hIndependent
  have hQFree := hFree.comap (Embedding.complEquiv f.symm.toEmbedding).isContained
  exact hQFree _ ⟨fun x hx y hy hxy => (compl_adj _ _ _).mpr ⟨hxy, hInd x hx y hy⟩, hCard⟩

def residualAtlasGood4 : List Nat := [1, 2, 3, 4, 5, 6]

private def witnesses4 : Array Nat := #[
  15, 0, 0, 0, 0, 0, 0]

private theorem atlas_witnesses_4 :
    ∀ i : Fin 7, i.val ∉ residualAtlasGood4 →
      AtlasFourWitness (atlasLevel4Rows[i.val]?.getD #[]) 4 (witnesses4[i.val]?.getD 0) := by
  decide +kernel

private def selectedEntries3 : Nat → Array (Array Nat)
  | 0 => #[
    #[0, 0, 0, 1, 2, 3, 0, 1, 2, 3],
    #[1, 1, 2, 0, 1, 3, 1, 2, 0, 3],
    #[2, 1, 0, 2, 1, 3, 0, 2, 1, 3],
    #[3, 2, 1, 2, 0, 3, 2, 0, 1, 3],
    #[4, 1, 0, 1, 2, 3, 0, 1, 2, 3],
    #[5, 2, 1, 0, 2, 3, 1, 0, 2, 3],
    #[6, 2, 0, 1, 2, 3, 0, 1, 2, 3],
    #[7, 6, 0, 1, 2, 3, 0, 1, 2, 3]]
  | 1 => #[
    #[0, 1, 0, 2, 3, 1, 0, 3, 1, 2],
    #[1, 3, 0, 2, 3, 1, 0, 3, 1, 2],
    #[2, 2, 0, 3, 1, 2, 0, 2, 3, 1],
    #[3, 4, 0, 3, 1, 2, 0, 2, 3, 1],
    #[4, 2, 0, 1, 3, 2, 0, 1, 3, 2],
    #[5, 4, 0, 1, 3, 2, 0, 1, 3, 2]]
  | 2 => #[
    #[0, 2, 1, 2, 3, 0, 3, 0, 1, 2],
    #[1, 4, 3, 0, 2, 1, 1, 3, 2, 0],
    #[2, 4, 0, 3, 2, 1, 0, 3, 2, 1],
    #[3, 5, 0, 3, 1, 2, 0, 2, 3, 1],
    #[4, 6, 0, 1, 3, 2, 0, 1, 3, 2]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck3_0 : selectedParentCheck 3 7 0 atlasLevel3Rows atlasLevel4Rows (selectedEntries3 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck3_1 : selectedParentCheck 3 7 1 atlasLevel3Rows atlasLevel4Rows (selectedEntries3 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck3_2 : selectedParentCheck 3 7 2 atlasLevel3Rows atlasLevel4Rows (selectedEntries3 2) = true := by
  decide +kernel

private theorem selectedChecks3 (i : Nat) (hi : i ∈ selectedGood3) :
    selectedParentCheck 3 7 i atlasLevel3Rows atlasLevel4Rows (selectedEntries3 i) = true := by
  simp only [selectedGood3, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact selectedCheck3_0
  · exact selectedCheck3_1
  · exact selectedCheck3_2

private theorem selectedCoverage4 (G : SimpleGraph (Fin 4))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := 4) (m := 7) atlasLevel4Rows ∧
      Nonempty (G ≃g Q) :=
  selectedAtlasExtension (N := 3) atlasLevel3Rows atlasLevel4Rows selectedGood3 selectedEntries3 (by decide)
    selectedCover3 selectedChecks3 G hTri hFree

theorem residual_atlas_cover_4 (G : SimpleGraph (Fin 4))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 7, i.val ∈ residualAtlasGood4 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel4Rows residualAtlasGood4 witnesses4
    atlas_witnesses_4 (selectedCoverage4 G hTri hFree) hFree

def residualAtlasGood5 : List Nat := [3, 4, 5, 7, 8, 9, 10, 11, 13]

private def witnesses5 : Array Nat := #[
  15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 15, 0]

private theorem atlas_witnesses_5 :
    ∀ i : Fin 14, i.val ∉ residualAtlasGood5 →
      AtlasFourWitness (atlasLevel5Rows[i.val]?.getD #[]) 5 (witnesses5[i.val]?.getD 0) := by
  decide +kernel

private def selectedEntries4 : Nat → Array (Array Nat)
  | 1 => #[
    #[0, 1, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
    #[1, 3, 1, 0, 3, 4, 2, 1, 0, 4, 2, 3],
    #[2, 3, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
    #[3, 7, 2, 3, 0, 1, 4, 2, 3, 0, 1, 4],
    #[4, 2, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
    #[5, 4, 1, 0, 4, 2, 3, 1, 0, 3, 4, 2],
    #[6, 4, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
    #[7, 10, 1, 2, 3, 0, 4, 3, 0, 1, 2, 4],
    #[8, 2, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
    #[9, 4, 1, 0, 2, 4, 3, 1, 0, 2, 4, 3],
    #[10, 4, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
    #[11, 10, 1, 2, 0, 3, 4, 2, 0, 1, 3, 4]]
  | 2 => #[
    #[0, 2, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
    #[1, 7, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
    #[2, 4, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
    #[3, 8, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
    #[4, 4, 0, 1, 4, 3, 2, 0, 1, 4, 3, 2],
    #[5, 8, 0, 1, 4, 3, 2, 0, 1, 4, 3, 2],
    #[6, 5, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
    #[7, 11, 0, 2, 3, 1, 4, 0, 3, 1, 2, 4],
    #[8, 6, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
    #[9, 10, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3]]
  | 3 => #[
    #[0, 3, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[1, 7, 4, 2, 0, 1, 3, 2, 3, 1, 4, 0],
    #[2, 7, 2, 4, 0, 1, 3, 2, 3, 0, 4, 1],
    #[4, 7, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
    #[5, 8, 2, 0, 3, 1, 4, 1, 3, 0, 2, 4],
    #[6, 8, 0, 2, 3, 1, 4, 0, 3, 1, 2, 4],
    #[8, 7, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3],
    #[9, 8, 2, 0, 1, 3, 4, 1, 2, 0, 3, 4],
    #[10, 8, 0, 2, 1, 3, 4, 0, 2, 1, 3, 4]]
  | 4 => #[
    #[0, 4, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[1, 8, 3, 0, 4, 2, 1, 1, 4, 3, 0, 2],
    #[2, 8, 0, 3, 2, 4, 1, 0, 4, 2, 1, 3],
    #[3, 9, 0, 4, 1, 3, 2, 0, 2, 4, 3, 1],
    #[4, 10, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2],
    #[6, 11, 0, 1, 4, 2, 3, 0, 1, 3, 4, 2],
    #[8, 10, 0, 1, 3, 4, 2, 0, 1, 4, 2, 3],
    #[9, 11, 1, 0, 2, 4, 3, 1, 0, 2, 4, 3]]
  | 5 => #[
    #[0, 5, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[1, 11, 4, 2, 3, 1, 0, 4, 3, 1, 2, 0],
    #[2, 11, 2, 4, 1, 3, 0, 4, 2, 0, 3, 1],
    #[4, 11, 2, 1, 4, 3, 0, 4, 1, 0, 3, 2],
    #[6, 13, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2],
    #[8, 11, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[9, 13, 3, 0, 1, 4, 2, 1, 2, 4, 0, 3]]
  | 6 => #[
    #[0, 6, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[1, 10, 3, 1, 2, 4, 0, 4, 1, 2, 0, 3],
    #[2, 10, 1, 3, 2, 4, 0, 4, 0, 2, 1, 3],
    #[3, 11, 2, 3, 0, 4, 1, 2, 4, 0, 1, 3],
    #[4, 10, 1, 2, 3, 4, 0, 4, 0, 1, 2, 3],
    #[5, 11, 2, 0, 3, 4, 1, 1, 4, 0, 2, 3],
    #[6, 11, 0, 2, 3, 4, 1, 0, 4, 1, 2, 3],
    #[7, 13, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4],
    #[8, 12, 0, 1, 2, 4, 3, 0, 1, 2, 4, 3]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_1 : selectedParentCheck 4 14 1 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_2 : selectedParentCheck 4 14 2 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_3 : selectedParentCheck 4 14 3 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_4 : selectedParentCheck 4 14 4 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_5 : selectedParentCheck 4 14 5 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck4_6 : selectedParentCheck 4 14 6 atlasLevel4Rows atlasLevel5Rows (selectedEntries4 6) = true := by
  decide +kernel

private theorem selectedChecks4 (i : Nat) (hi : i ∈ residualAtlasGood4) :
    selectedParentCheck 4 14 i atlasLevel4Rows atlasLevel5Rows (selectedEntries4 i) = true := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact selectedCheck4_1
  · exact selectedCheck4_2
  · exact selectedCheck4_3
  · exact selectedCheck4_4
  · exact selectedCheck4_5
  · exact selectedCheck4_6

private theorem selectedCoverage5 (G : SimpleGraph (Fin 5))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows ∧
      Nonempty (G ≃g Q) :=
  selectedAtlasExtension (N := 7) atlasLevel4Rows atlasLevel5Rows residualAtlasGood4 selectedEntries4 (by decide)
    residual_atlas_cover_4 selectedChecks4 G hTri hFree

theorem residual_atlas_cover_5 (G : SimpleGraph (Fin 5))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 14, i.val ∈ residualAtlasGood5 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel5Rows residualAtlasGood5 witnesses5
    atlas_witnesses_5 (selectedCoverage5 G hTri hFree) hFree

def residualAtlasGood6 : List Nat := [9, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

private def witnesses6 : Array Nat := #[
  15, 15, 15, 23, 15, 39, 15, 27, 39, 0, 15, 27, 15, 15, 0, 0, 0, 29, 0, 0,
  0, 0, 23, 0, 0, 0, 15, 15, 0, 15, 15, 0, 0, 0, 27, 15, 15, 15]

private theorem atlas_witnesses_6 :
    ∀ i : Fin 38, i.val ∉ residualAtlasGood6 →
      AtlasFourWitness (atlasLevel6Rows[i.val]?.getD #[]) 6 (witnesses6[i.val]?.getD 0) := by
  decide +kernel

private def selectedEntries5 : Nat → Array (Array Nat)
  | 3 => #[
    #[0, 3, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[1, 14, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[2, 7, 0, 5, 3, 1, 2, 4, 0, 3, 4, 2, 5, 1],
    #[3, 15, 2, 5, 3, 0, 1, 4, 3, 4, 0, 2, 5, 1],
    #[4, 7, 0, 3, 5, 1, 2, 4, 0, 3, 4, 1, 5, 2],
    #[5, 15, 2, 3, 5, 0, 1, 4, 3, 4, 0, 1, 5, 2],
    #[8, 7, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
    #[9, 15, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
    #[10, 8, 0, 3, 1, 4, 2, 5, 0, 2, 4, 1, 3, 5],
    #[11, 21, 2, 3, 0, 4, 1, 5, 2, 4, 0, 1, 3, 5],
    #[12, 8, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
    #[13, 21, 2, 0, 3, 4, 1, 5, 1, 4, 0, 2, 3, 5],
    #[16, 7, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
    #[17, 15, 2, 0, 1, 3, 5, 4, 1, 2, 0, 3, 5, 4],
    #[18, 8, 0, 3, 1, 2, 4, 5, 0, 2, 3, 1, 4, 5],
    #[19, 21, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5],
    #[20, 8, 0, 1, 3, 2, 4, 5, 0, 1, 3, 2, 4, 5],
    #[21, 21, 2, 0, 3, 1, 4, 5, 1, 3, 0, 2, 4, 5]]
  | 4 => #[
    #[0, 4, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[1, 15, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[2, 8, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
    #[3, 19, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
    #[4, 8, 0, 1, 4, 3, 5, 2, 0, 1, 5, 3, 2, 4],
    #[5, 19, 0, 1, 4, 3, 5, 2, 0, 1, 5, 3, 2, 4],
    #[6, 9, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
    #[7, 33, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 5],
    #[8, 10, 0, 2, 1, 5, 4, 3, 0, 2, 1, 5, 4, 3],
    #[9, 21, 0, 2, 1, 5, 4, 3, 0, 2, 1, 5, 4, 3],
    #[12, 11, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
    #[13, 28, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
    #[16, 10, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
    #[17, 21, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
    #[18, 11, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
    #[19, 28, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4]]
  | 5 => #[
    #[0, 5, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[1, 16, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[2, 11, 0, 5, 3, 4, 2, 1, 0, 5, 4, 2, 3, 1],
    #[3, 18, 0, 5, 3, 4, 2, 1, 0, 5, 4, 2, 3, 1],
    #[4, 11, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
    #[5, 18, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
    #[8, 11, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
    #[9, 18, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
    #[12, 13, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
    #[13, 23, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
    #[16, 11, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[17, 18, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[18, 13, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4],
    #[19, 23, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]]
  | 7 => #[
    #[0, 7, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 26, 4, 0, 2, 3, 5, 1, 1, 5, 2, 3, 0, 4],
    #[2, 26, 0, 4, 2, 3, 5, 1, 0, 5, 2, 3, 1, 4],
    #[4, 15, 0, 1, 5, 2, 4, 3, 0, 1, 3, 5, 4, 2],
    #[5, 19, 2, 0, 5, 1, 3, 4, 1, 3, 0, 4, 5, 2],
    #[6, 19, 0, 2, 5, 1, 3, 4, 0, 3, 1, 4, 5, 2],
    #[8, 15, 0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3],
    #[9, 19, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
    #[10, 19, 0, 2, 1, 5, 3, 4, 0, 2, 1, 4, 5, 3],
    #[12, 16, 0, 1, 2, 5, 3, 4, 0, 1, 2, 4, 5, 3],
    #[13, 18, 1, 0, 3, 4, 2, 5, 1, 0, 4, 2, 3, 5],
    #[14, 18, 0, 1, 3, 4, 2, 5, 0, 1, 4, 2, 3, 5],
    #[16, 17, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 5, 4],
    #[17, 22, 3, 0, 1, 2, 5, 4, 1, 2, 3, 0, 5, 4],
    #[18, 22, 0, 3, 1, 2, 5, 4, 0, 2, 3, 1, 5, 4]]
  | 8 => #[
    #[0, 8, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 19, 3, 0, 5, 2, 4, 1, 1, 5, 3, 0, 4, 2],
    #[2, 19, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
    #[3, 20, 0, 4, 1, 5, 3, 2, 0, 2, 5, 4, 1, 3],
    #[4, 22, 1, 0, 5, 3, 4, 2, 1, 0, 5, 3, 4, 2],
    #[6, 33, 0, 2, 5, 1, 3, 4, 0, 3, 1, 4, 5, 2],
    #[8, 22, 0, 1, 3, 5, 4, 2, 0, 1, 5, 2, 4, 3],
    #[9, 33, 2, 0, 1, 5, 3, 4, 1, 2, 0, 4, 5, 3],
    #[12, 30, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
    #[16, 21, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
    #[17, 18, 2, 0, 3, 1, 5, 4, 1, 3, 0, 2, 5, 4],
    #[18, 18, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4],
    #[19, 31, 0, 2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4]]
  | 9 => #[
    #[0, 9, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 33, 5, 3, 4, 1, 2, 0, 5, 3, 4, 1, 2, 0],
    #[2, 33, 3, 5, 1, 4, 2, 0, 5, 2, 4, 0, 3, 1],
    #[4, 33, 3, 1, 5, 2, 4, 0, 5, 1, 3, 0, 4, 2],
    #[6, 32, 2, 4, 5, 0, 1, 3, 3, 4, 0, 5, 1, 2],
    #[8, 33, 1, 3, 2, 5, 4, 0, 5, 0, 2, 1, 4, 3],
    #[9, 32, 4, 2, 0, 5, 1, 3, 2, 4, 1, 5, 0, 3],
    #[12, 32, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
    #[16, 33, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[17, 32, 4, 0, 2, 1, 5, 3, 1, 3, 2, 5, 0, 4],
    #[18, 32, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]]
  | 10 => #[
    #[0, 10, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 22, 3, 1, 2, 4, 5, 0, 5, 1, 2, 0, 3, 4],
    #[2, 21, 0, 4, 2, 3, 5, 1, 0, 5, 2, 3, 1, 4],
    #[3, 33, 2, 3, 0, 4, 5, 1, 2, 5, 0, 1, 3, 4],
    #[4, 21, 0, 2, 4, 3, 5, 1, 0, 5, 1, 3, 2, 4],
    #[5, 33, 2, 0, 3, 4, 5, 1, 1, 5, 0, 2, 3, 4],
    #[6, 18, 0, 3, 4, 1, 5, 2, 0, 3, 5, 1, 2, 4],
    #[7, 32, 0, 2, 3, 1, 5, 4, 0, 3, 1, 2, 5, 4],
    #[8, 27, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[10, 28, 0, 3, 1, 4, 5, 2, 0, 2, 5, 1, 3, 4],
    #[12, 28, 0, 1, 3, 4, 5, 2, 0, 1, 5, 2, 3, 4],
    #[14, 23, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5],
    #[16, 29, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4],
    #[17, 34, 2, 0, 1, 3, 5, 4, 1, 2, 0, 3, 5, 4]]
  | 11 => #[
    #[0, 11, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 18, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[2, 30, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 4, 1],
    #[3, 32, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 4, 1],
    #[4, 28, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
    #[5, 31, 0, 3, 5, 2, 4, 1, 0, 5, 3, 1, 4, 2],
    #[8, 28, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
    #[9, 31, 0, 3, 2, 5, 4, 1, 0, 5, 2, 1, 4, 3],
    #[12, 23, 0, 1, 4, 5, 3, 2, 0, 1, 5, 4, 2, 3],
    #[13, 24, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3],
    #[16, 34, 0, 2, 3, 4, 5, 1, 0, 5, 1, 2, 3, 4],
    #[18, 36, 0, 4, 1, 2, 5, 3, 0, 2, 3, 5, 1, 4]]
  | 13 => #[
    #[0, 13, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[1, 23, 3, 1, 2, 4, 5, 0, 5, 1, 2, 0, 3, 4],
    #[2, 23, 1, 3, 2, 4, 5, 0, 5, 0, 2, 1, 3, 4],
    #[3, 24, 4, 5, 0, 2, 3, 1, 2, 5, 3, 4, 0, 1],
    #[4, 23, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[5, 24, 4, 0, 5, 2, 3, 1, 1, 5, 3, 4, 0, 2],
    #[6, 24, 0, 4, 5, 2, 3, 1, 0, 5, 3, 4, 1, 2],
    #[7, 25, 0, 4, 5, 1, 2, 3, 0, 3, 4, 5, 1, 2],
    #[8, 36, 1, 2, 3, 5, 4, 0, 5, 0, 1, 2, 4, 3],
    #[16, 36, 1, 2, 3, 4, 5, 0, 5, 0, 1, 2, 3, 4],
    #[24, 37, 0, 1, 2, 4, 5, 3, 0, 1, 2, 5, 3, 4]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_3 : selectedParentCheck 5 38 3 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_4 : selectedParentCheck 5 38 4 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_5 : selectedParentCheck 5 38 5 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_7 : selectedParentCheck 5 38 7 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_8 : selectedParentCheck 5 38 8 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_9 : selectedParentCheck 5 38 9 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_10 : selectedParentCheck 5 38 10 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_11 : selectedParentCheck 5 38 11 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck5_13 : selectedParentCheck 5 38 13 atlasLevel5Rows atlasLevel6Rows (selectedEntries5 13) = true := by
  decide +kernel

private theorem selectedChecks5 (i : Nat) (hi : i ∈ residualAtlasGood5) :
    selectedParentCheck 5 38 i atlasLevel5Rows atlasLevel6Rows (selectedEntries5 i) = true := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selectedCheck5_3
  · exact selectedCheck5_4
  · exact selectedCheck5_5
  · exact selectedCheck5_7
  · exact selectedCheck5_8
  · exact selectedCheck5_9
  · exact selectedCheck5_10
  · exact selectedCheck5_11
  · exact selectedCheck5_13

private theorem selectedCoverage6 (G : SimpleGraph (Fin 6))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := 6) (m := 38) atlasLevel6Rows ∧
      Nonempty (G ≃g Q) :=
  selectedAtlasExtension (N := 14) atlasLevel5Rows atlasLevel6Rows residualAtlasGood5 selectedEntries5 (by decide)
    residual_atlas_cover_5 selectedChecks5 G hTri hFree

theorem residual_atlas_cover_6 (G : SimpleGraph (Fin 6))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 38, i.val ∈ residualAtlasGood6 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel6Rows residualAtlasGood6 witnesses6
    atlas_witnesses_6 (selectedCoverage6 G hTri hFree) hFree

def residualAtlasGood7 : List Nat := [40, 46, 55, 56, 57, 63, 70, 76, 88]

private def witnesses7 : Array Nat := #[
  15, 15, 15, 15, 15, 15, 15, 23, 15, 39, 15, 15, 15, 15, 43, 27, 75, 27, 75, 39,
  51, 15, 15, 15, 99, 99, 15, 15, 15, 15, 15, 75, 27, 39, 15, 15, 15, 15, 53, 77,
  0, 29, 53, 29, 29, 57, 0, 77, 29, 75, 51, 99, 75, 27, 51, 0, 0, 0, 30, 71,
  39, 99, 23, 0, 60, 15, 15, 15, 15, 75, 0, 15, 15, 15, 15, 71, 0, 30, 71, 15,
  15, 15, 27, 23, 15, 15, 15, 15, 0, 46, 29, 51, 27, 57, 53, 57, 39, 15, 15, 15,
  15, 15, 51, 15, 29, 15, 15]

private theorem atlas_witnesses_7 :
    ∀ i : Fin 107, i.val ∉ residualAtlasGood7 →
      AtlasFourWitness (atlasLevel7Rows[i.val]?.getD #[]) 7 (witnesses7[i.val]?.getD 0) := by
  decide +kernel

private def selectedEntries6 : Nat → Array (Array Nat)
  | 9 => #[
    #[0, 9, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[1, 40, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[2, 33, 0, 6, 4, 5, 2, 3, 1, 0, 6, 4, 5, 2, 3, 1],
    #[3, 46, 0, 6, 4, 5, 2, 3, 1, 0, 6, 4, 5, 2, 3, 1],
    #[4, 33, 0, 4, 6, 2, 5, 3, 1, 0, 6, 3, 5, 1, 4, 2],
    #[5, 46, 0, 4, 6, 2, 5, 3, 1, 0, 6, 3, 5, 1, 4, 2],
    #[8, 33, 0, 4, 2, 6, 3, 5, 1, 0, 6, 2, 4, 1, 5, 3],
    #[9, 46, 0, 4, 2, 6, 3, 5, 1, 0, 6, 2, 4, 1, 5, 3],
    #[12, 32, 0, 3, 5, 6, 1, 2, 4, 0, 4, 5, 1, 6, 2, 3],
    #[13, 70, 0, 3, 5, 6, 1, 2, 4, 0, 4, 5, 1, 6, 2, 3],
    #[16, 33, 0, 2, 4, 3, 6, 5, 1, 0, 6, 1, 3, 2, 5, 4],
    #[17, 46, 0, 2, 4, 3, 6, 5, 1, 0, 6, 1, 3, 2, 5, 4],
    #[18, 32, 0, 5, 3, 1, 6, 2, 4, 0, 3, 5, 2, 6, 1, 4],
    #[19, 70, 0, 5, 3, 1, 6, 2, 4, 0, 3, 5, 2, 6, 1, 4],
    #[24, 32, 0, 1, 2, 5, 6, 3, 4, 0, 1, 2, 5, 6, 3, 4],
    #[25, 70, 0, 1, 2, 5, 6, 3, 4, 0, 1, 2, 5, 6, 3, 4],
    #[32, 33, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[33, 46, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[34, 32, 0, 5, 1, 3, 2, 6, 4, 0, 2, 4, 3, 6, 1, 5],
    #[35, 70, 0, 5, 1, 3, 2, 6, 4, 0, 2, 4, 3, 6, 1, 5],
    #[36, 32, 0, 1, 5, 2, 3, 6, 4, 0, 1, 3, 4, 6, 2, 5],
    #[37, 70, 0, 1, 5, 2, 3, 6, 4, 0, 1, 3, 4, 6, 2, 5]]
  | 14 => #[
    #[0, 14, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 38, 6, 4, 0, 1, 2, 3, 5, 2, 3, 4, 5, 1, 6, 0],
    #[2, 38, 4, 6, 0, 1, 2, 3, 5, 2, 3, 4, 5, 0, 6, 1],
    #[4, 38, 0, 1, 6, 4, 2, 3, 5, 0, 1, 4, 5, 3, 6, 2],
    #[5, 39, 4, 2, 5, 3, 0, 1, 6, 4, 5, 1, 3, 0, 2, 6],
    #[6, 39, 2, 4, 5, 3, 0, 1, 6, 4, 5, 0, 3, 1, 2, 6],
    #[8, 38, 0, 1, 4, 6, 2, 3, 5, 0, 1, 4, 5, 2, 6, 3],
    #[9, 39, 4, 2, 3, 5, 0, 1, 6, 4, 5, 1, 2, 0, 3, 6],
    #[10, 39, 2, 4, 3, 5, 0, 1, 6, 4, 5, 0, 2, 1, 3, 6],
    #[16, 38, 0, 1, 2, 3, 6, 4, 5, 0, 1, 2, 3, 5, 6, 4],
    #[17, 39, 4, 2, 0, 1, 5, 3, 6, 2, 3, 1, 5, 0, 4, 6],
    #[18, 39, 2, 4, 0, 1, 5, 3, 6, 2, 3, 0, 5, 1, 4, 6],
    #[20, 39, 0, 1, 4, 2, 5, 3, 6, 0, 1, 3, 5, 2, 4, 6],
    #[21, 59, 3, 0, 4, 1, 5, 2, 6, 1, 3, 5, 0, 2, 4, 6],
    #[22, 59, 0, 3, 4, 1, 5, 2, 6, 0, 3, 5, 1, 2, 4, 6],
    #[24, 39, 0, 1, 2, 4, 5, 3, 6, 0, 1, 2, 5, 3, 4, 6],
    #[25, 59, 3, 0, 1, 4, 5, 2, 6, 1, 2, 5, 0, 3, 4, 6],
    #[26, 59, 0, 3, 1, 4, 5, 2, 6, 0, 2, 5, 1, 3, 4, 6],
    #[32, 38, 0, 1, 2, 3, 4, 6, 5, 0, 1, 2, 3, 4, 6, 5],
    #[33, 39, 4, 2, 0, 1, 3, 5, 6, 2, 3, 1, 4, 0, 5, 6],
    #[34, 39, 2, 4, 0, 1, 3, 5, 6, 2, 3, 0, 4, 1, 5, 6],
    #[36, 39, 0, 1, 4, 2, 3, 5, 6, 0, 1, 3, 4, 2, 5, 6],
    #[37, 59, 3, 0, 4, 1, 2, 5, 6, 1, 3, 4, 0, 2, 5, 6],
    #[38, 59, 0, 3, 4, 1, 2, 5, 6, 0, 3, 4, 1, 2, 5, 6],
    #[40, 39, 0, 1, 2, 4, 3, 5, 6, 0, 1, 2, 4, 3, 5, 6],
    #[41, 59, 3, 0, 1, 4, 2, 5, 6, 1, 2, 4, 0, 3, 5, 6],
    #[42, 59, 0, 3, 1, 4, 2, 5, 6, 0, 2, 4, 1, 3, 5, 6]]
  | 15 => #[
    #[0, 15, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 65, 4, 0, 2, 3, 5, 6, 1, 1, 6, 2, 3, 0, 4, 5],
    #[2, 65, 0, 4, 2, 3, 5, 6, 1, 0, 6, 2, 3, 1, 4, 5],
    #[4, 39, 0, 1, 5, 2, 6, 4, 3, 0, 1, 3, 6, 5, 2, 4],
    #[5, 50, 2, 0, 6, 1, 5, 3, 4, 1, 3, 0, 5, 6, 4, 2],
    #[6, 50, 0, 2, 6, 1, 5, 3, 4, 0, 3, 1, 5, 6, 4, 2],
    #[8, 39, 0, 1, 2, 5, 4, 6, 3, 0, 1, 2, 6, 4, 3, 5],
    #[9, 50, 2, 0, 1, 6, 3, 5, 4, 1, 2, 0, 4, 6, 5, 3],
    #[10, 50, 0, 2, 1, 6, 3, 5, 4, 0, 2, 1, 4, 6, 5, 3],
    #[12, 40, 0, 1, 2, 6, 3, 5, 4, 0, 1, 2, 4, 6, 5, 3],
    #[13, 46, 1, 0, 4, 5, 2, 3, 6, 1, 0, 4, 5, 2, 3, 6],
    #[14, 46, 0, 1, 4, 5, 2, 3, 6, 0, 1, 4, 5, 2, 3, 6],
    #[16, 41, 0, 1, 3, 2, 6, 5, 4, 0, 1, 3, 2, 6, 5, 4],
    #[17, 60, 3, 0, 2, 1, 6, 4, 5, 1, 3, 2, 0, 5, 6, 4],
    #[18, 60, 0, 3, 2, 1, 6, 4, 5, 0, 3, 2, 1, 5, 6, 4],
    #[24, 42, 0, 1, 2, 3, 6, 4, 5, 0, 1, 2, 3, 5, 6, 4],
    #[25, 52, 2, 0, 1, 4, 5, 3, 6, 1, 2, 0, 5, 3, 4, 6],
    #[26, 52, 0, 2, 1, 4, 5, 3, 6, 0, 2, 1, 5, 3, 4, 6],
    #[32, 41, 0, 1, 2, 3, 5, 6, 4, 0, 1, 2, 3, 6, 4, 5],
    #[33, 60, 3, 0, 1, 2, 4, 6, 5, 1, 2, 3, 0, 4, 6, 5],
    #[34, 60, 0, 3, 1, 2, 4, 6, 5, 0, 2, 3, 1, 4, 6, 5],
    #[36, 42, 0, 1, 3, 2, 4, 6, 5, 0, 1, 3, 2, 4, 6, 5],
    #[37, 52, 2, 0, 4, 1, 3, 5, 6, 1, 3, 0, 4, 2, 5, 6],
    #[38, 52, 0, 2, 4, 1, 3, 5, 6, 0, 3, 1, 4, 2, 5, 6]]
  | 16 => #[
    #[0, 16, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 49, 2, 0, 3, 4, 5, 6, 1, 1, 6, 0, 2, 3, 4, 5],
    #[2, 49, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[4, 42, 0, 1, 6, 4, 5, 3, 2, 0, 1, 6, 5, 3, 4, 2],
    #[5, 45, 1, 0, 6, 4, 5, 2, 3, 1, 0, 5, 6, 3, 4, 2],
    #[6, 45, 0, 1, 6, 4, 5, 2, 3, 0, 1, 5, 6, 3, 4, 2],
    #[8, 42, 0, 1, 4, 6, 3, 5, 2, 0, 1, 6, 4, 2, 5, 3],
    #[9, 45, 1, 0, 4, 6, 2, 5, 3, 1, 0, 4, 6, 2, 5, 3],
    #[10, 45, 0, 1, 4, 6, 2, 5, 3, 0, 1, 4, 6, 2, 5, 3],
    #[16, 42, 0, 1, 4, 3, 6, 5, 2, 0, 1, 6, 3, 2, 5, 4],
    #[17, 45, 1, 0, 4, 2, 6, 5, 3, 1, 0, 3, 6, 2, 5, 4],
    #[18, 45, 0, 1, 4, 2, 6, 5, 3, 0, 1, 3, 6, 2, 5, 4],
    #[24, 44, 0, 1, 2, 5, 6, 3, 4, 0, 1, 2, 5, 6, 3, 4],
    #[25, 47, 1, 0, 2, 4, 5, 3, 6, 1, 0, 2, 5, 3, 4, 6],
    #[26, 47, 0, 1, 2, 4, 5, 3, 6, 0, 1, 2, 5, 3, 4, 6],
    #[32, 42, 0, 1, 3, 4, 5, 6, 2, 0, 1, 6, 2, 3, 4, 5],
    #[33, 45, 1, 0, 2, 4, 5, 6, 3, 1, 0, 2, 6, 3, 4, 5],
    #[34, 45, 0, 1, 2, 4, 5, 6, 3, 0, 1, 2, 6, 3, 4, 5],
    #[36, 44, 0, 1, 5, 2, 3, 6, 4, 0, 1, 3, 4, 6, 2, 5],
    #[37, 47, 1, 0, 4, 2, 3, 5, 6, 1, 0, 3, 4, 2, 5, 6],
    #[38, 47, 0, 1, 4, 2, 3, 5, 6, 0, 1, 3, 4, 2, 5, 6]]
  | 18 => #[
    #[0, 18, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 45, 1, 3, 2, 4, 5, 6, 0, 6, 0, 2, 1, 3, 4, 5],
    #[2, 78, 0, 5, 2, 3, 4, 6, 1, 0, 6, 2, 3, 4, 1, 5],
    #[4, 53, 0, 2, 5, 3, 4, 6, 1, 0, 6, 1, 3, 4, 2, 5],
    #[5, 58, 0, 1, 6, 3, 4, 5, 2, 0, 1, 6, 3, 4, 5, 2],
    #[6, 71, 0, 4, 5, 2, 3, 6, 1, 0, 6, 3, 4, 1, 2, 5],
    #[8, 52, 0, 2, 3, 5, 4, 6, 1, 0, 6, 1, 2, 4, 3, 5],
    #[9, 57, 0, 1, 4, 6, 3, 5, 2, 0, 1, 6, 4, 2, 5, 3],
    #[10, 69, 0, 4, 1, 5, 2, 6, 3, 0, 2, 4, 6, 1, 3, 5],
    #[16, 52, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[17, 57, 0, 1, 4, 3, 6, 5, 2, 0, 1, 6, 3, 2, 5, 4],
    #[18, 69, 0, 4, 1, 2, 5, 6, 3, 0, 2, 3, 6, 1, 4, 5],
    #[24, 47, 0, 1, 2, 4, 5, 6, 3, 0, 1, 2, 6, 3, 4, 5],
    #[25, 63, 0, 1, 2, 5, 6, 4, 3, 0, 1, 2, 6, 5, 3, 4],
    #[26, 51, 0, 2, 1, 3, 4, 5, 6, 0, 2, 1, 3, 4, 5, 6],
    #[32, 54, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[33, 64, 0, 2, 1, 4, 5, 6, 3, 0, 2, 1, 6, 3, 4, 5],
    #[36, 48, 0, 1, 5, 2, 3, 6, 4, 0, 1, 3, 4, 6, 2, 5],
    #[37, 89, 0, 1, 4, 2, 3, 6, 5, 0, 1, 3, 4, 2, 6, 5]]
  | 19 => #[
    #[0, 19, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 50, 3, 0, 5, 2, 6, 4, 1, 1, 6, 3, 0, 5, 2, 4],
    #[2, 50, 0, 3, 2, 5, 4, 6, 1, 0, 6, 2, 1, 4, 3, 5],
    #[3, 55, 0, 4, 1, 6, 3, 5, 2, 0, 2, 6, 4, 1, 5, 3],
    #[4, 62, 1, 0, 6, 3, 5, 4, 2, 1, 0, 6, 3, 5, 4, 2],
    #[6, 91, 0, 3, 6, 1, 4, 2, 5, 0, 3, 5, 1, 4, 6, 2],
    #[8, 62, 0, 1, 3, 6, 4, 5, 2, 0, 1, 6, 2, 4, 5, 3],
    #[9, 91, 3, 0, 1, 6, 2, 4, 5, 1, 2, 4, 0, 5, 6, 3],
    #[12, 83, 0, 1, 5, 6, 2, 3, 4, 0, 1, 4, 5, 6, 2, 3],
    #[16, 60, 1, 0, 4, 3, 6, 5, 2, 1, 0, 6, 3, 2, 5, 4],
    #[17, 45, 2, 0, 4, 1, 6, 3, 5, 1, 3, 0, 5, 2, 6, 4],
    #[18, 46, 0, 3, 1, 2, 6, 4, 5, 0, 2, 3, 1, 5, 6, 4],
    #[19, 57, 3, 1, 4, 0, 6, 2, 5, 3, 1, 5, 0, 2, 6, 4],
    #[24, 53, 0, 1, 2, 5, 6, 3, 4, 0, 1, 2, 5, 6, 3, 4],
    #[25, 69, 2, 0, 1, 4, 5, 3, 6, 1, 2, 0, 5, 3, 4, 6],
    #[32, 60, 0, 1, 3, 4, 5, 6, 2, 0, 1, 6, 2, 3, 4, 5],
    #[33, 46, 3, 0, 2, 1, 4, 6, 5, 1, 3, 2, 0, 4, 6, 5],
    #[34, 45, 0, 2, 1, 4, 3, 6, 5, 0, 2, 1, 4, 3, 6, 5],
    #[35, 57, 1, 3, 0, 4, 2, 6, 5, 2, 0, 4, 1, 3, 6, 5],
    #[36, 53, 1, 0, 5, 2, 3, 6, 4, 1, 0, 3, 4, 6, 2, 5],
    #[38, 69, 0, 2, 4, 1, 3, 5, 6, 0, 3, 1, 4, 2, 5, 6]]
  | 20 => #[
    #[0, 20, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 91, 6, 4, 5, 2, 3, 1, 0, 6, 5, 3, 4, 1, 2, 0],
    #[2, 91, 4, 6, 2, 5, 1, 3, 0, 6, 4, 2, 5, 0, 3, 1],
    #[4, 91, 4, 2, 6, 1, 5, 3, 0, 6, 3, 1, 5, 0, 4, 2],
    #[6, 58, 3, 5, 6, 1, 2, 0, 4, 5, 3, 4, 0, 6, 1, 2],
    #[8, 91, 2, 4, 1, 6, 3, 5, 0, 6, 2, 0, 4, 1, 5, 3],
    #[9, 58, 5, 3, 1, 6, 0, 2, 4, 4, 2, 5, 1, 6, 0, 3],
    #[12, 88, 0, 1, 5, 6, 2, 3, 4, 0, 1, 4, 5, 6, 2, 3],
    #[16, 91, 2, 1, 4, 3, 6, 5, 0, 6, 1, 0, 3, 2, 5, 4],
    #[17, 58, 5, 1, 3, 0, 6, 2, 4, 3, 1, 5, 2, 6, 0, 4],
    #[18, 88, 0, 5, 1, 2, 6, 3, 4, 0, 2, 3, 5, 6, 1, 4],
    #[24, 58, 0, 1, 2, 5, 6, 3, 4, 0, 1, 2, 5, 6, 3, 4],
    #[25, 75, 3, 0, 1, 4, 5, 2, 6, 1, 2, 5, 0, 3, 4, 6],
    #[32, 91, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[33, 88, 5, 0, 2, 1, 3, 6, 4, 1, 3, 2, 4, 6, 0, 5],
    #[34, 58, 1, 5, 0, 3, 2, 6, 4, 2, 0, 4, 3, 6, 1, 5],
    #[36, 58, 1, 0, 5, 2, 3, 6, 4, 1, 0, 3, 4, 6, 2, 5],
    #[38, 75, 0, 3, 4, 1, 2, 5, 6, 0, 3, 4, 1, 2, 5, 6]]
  | 21 => #[
    #[0, 21, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 60, 3, 1, 2, 5, 4, 6, 0, 6, 1, 2, 0, 4, 3, 5],
    #[2, 60, 1, 3, 2, 4, 5, 6, 0, 6, 0, 2, 1, 3, 4, 5],
    #[3, 91, 2, 3, 0, 4, 5, 6, 1, 2, 6, 0, 1, 3, 4, 5],
    #[4, 59, 0, 2, 4, 3, 5, 6, 1, 0, 6, 1, 3, 2, 4, 5],
    #[5, 46, 3, 0, 4, 5, 1, 6, 2, 1, 4, 6, 0, 2, 3, 5],
    #[6, 46, 0, 3, 4, 1, 5, 6, 2, 0, 3, 6, 1, 2, 4, 5],
    #[7, 88, 0, 2, 4, 1, 3, 6, 5, 0, 3, 1, 4, 2, 6, 5],
    #[8, 66, 1, 0, 3, 5, 4, 6, 2, 1, 0, 6, 2, 4, 3, 5],
    #[10, 82, 0, 2, 1, 5, 4, 6, 3, 0, 2, 1, 6, 4, 3, 5],
    #[12, 52, 1, 0, 4, 5, 2, 6, 3, 1, 0, 4, 6, 2, 3, 5],
    #[14, 70, 0, 2, 3, 4, 1, 5, 6, 0, 4, 1, 2, 3, 5, 6],
    #[16, 66, 0, 1, 3, 4, 5, 6, 2, 0, 1, 6, 2, 3, 4, 5],
    #[17, 82, 2, 0, 1, 4, 5, 6, 3, 1, 2, 0, 6, 3, 4, 5],
    #[20, 52, 0, 1, 4, 2, 5, 6, 3, 0, 1, 3, 6, 2, 4, 5],
    #[21, 70, 2, 0, 3, 1, 4, 5, 6, 1, 3, 0, 2, 4, 5, 6],
    #[24, 67, 0, 1, 2, 4, 5, 6, 3, 0, 1, 2, 6, 3, 4, 5],
    #[28, 61, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6],
    #[32, 68, 0, 1, 2, 4, 5, 6, 3, 0, 1, 2, 6, 3, 4, 5],
    #[33, 54, 3, 0, 1, 4, 2, 6, 5, 1, 2, 4, 0, 3, 6, 5],
    #[34, 54, 0, 3, 1, 2, 4, 6, 5, 0, 2, 3, 1, 4, 6, 5],
    #[35, 93, 1, 2, 0, 3, 4, 6, 5, 2, 0, 1, 3, 4, 6, 5]]
  | 23 => #[
    #[0, 23, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 47, 1, 2, 3, 6, 4, 5, 0, 6, 0, 1, 2, 4, 5, 3],
    #[2, 61, 0, 4, 2, 3, 5, 6, 1, 0, 6, 2, 3, 1, 4, 5],
    #[3, 63, 0, 4, 2, 3, 5, 6, 1, 0, 6, 2, 3, 1, 4, 5],
    #[4, 61, 0, 2, 4, 3, 5, 6, 1, 0, 6, 1, 3, 2, 4, 5],
    #[5, 63, 0, 2, 4, 3, 5, 6, 1, 0, 6, 1, 3, 2, 4, 5],
    #[6, 51, 0, 3, 4, 2, 5, 6, 1, 0, 6, 3, 1, 2, 4, 5],
    #[7, 56, 0, 5, 6, 1, 3, 4, 2, 0, 3, 6, 4, 5, 1, 2],
    #[8, 97, 0, 2, 3, 6, 4, 5, 1, 0, 6, 1, 2, 4, 5, 3],
    #[10, 94, 0, 3, 1, 6, 4, 5, 2, 0, 2, 6, 1, 4, 5, 3],
    #[12, 94, 0, 1, 3, 6, 4, 5, 2, 0, 1, 6, 2, 4, 5, 3],
    #[14, 95, 0, 1, 2, 6, 3, 4, 5, 0, 1, 2, 4, 5, 6, 3],
    #[16, 73, 0, 2, 3, 4, 6, 5, 1, 0, 6, 1, 2, 3, 5, 4],
    #[17, 89, 0, 2, 3, 5, 6, 4, 1, 0, 6, 1, 2, 5, 3, 4],
    #[32, 73, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[33, 89, 0, 2, 3, 5, 4, 6, 1, 0, 6, 1, 2, 4, 3, 5],
    #[48, 74, 0, 1, 2, 4, 5, 6, 3, 0, 1, 2, 6, 3, 4, 5],
    #[49, 77, 0, 1, 2, 3, 5, 6, 4, 0, 1, 2, 3, 6, 4, 5]]
  | 24 => #[
    #[0, 24, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 51, 2, 1, 5, 6, 3, 4, 0, 6, 1, 0, 4, 5, 2, 3],
    #[2, 51, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[3, 56, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[4, 94, 2, 1, 6, 3, 4, 5, 0, 6, 1, 0, 3, 4, 5, 2],
    #[6, 102, 0, 3, 6, 2, 4, 5, 1, 0, 6, 3, 1, 4, 5, 2],
    #[8, 94, 2, 1, 3, 6, 4, 5, 0, 6, 1, 0, 2, 4, 5, 3],
    #[10, 102, 0, 3, 2, 6, 4, 5, 1, 0, 6, 2, 1, 4, 5, 3],
    #[12, 77, 1, 0, 5, 6, 3, 4, 2, 1, 0, 6, 4, 5, 2, 3],
    #[14, 104, 0, 1, 5, 6, 2, 3, 4, 0, 1, 4, 5, 6, 2, 3],
    #[16, 94, 1, 2, 4, 5, 6, 3, 0, 6, 0, 1, 5, 2, 3, 4],
    #[17, 102, 3, 0, 4, 5, 6, 2, 1, 1, 6, 5, 0, 2, 3, 4],
    #[32, 94, 1, 2, 4, 5, 3, 6, 0, 6, 0, 1, 4, 2, 3, 5],
    #[33, 102, 3, 0, 4, 5, 2, 6, 1, 1, 6, 4, 0, 2, 3, 5],
    #[48, 77, 0, 1, 3, 4, 5, 6, 2, 0, 1, 6, 2, 3, 4, 5],
    #[49, 104, 1, 0, 2, 3, 5, 6, 4, 1, 0, 2, 3, 6, 4, 5]]
  | 25 => #[
    #[0, 25, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 95, 6, 3, 4, 5, 1, 2, 0, 6, 4, 5, 1, 2, 3, 0],
    #[2, 95, 3, 6, 1, 2, 4, 5, 0, 6, 2, 3, 0, 4, 5, 1],
    #[4, 95, 3, 1, 6, 2, 4, 5, 0, 6, 1, 3, 0, 4, 5, 2],
    #[6, 104, 2, 5, 6, 1, 3, 4, 0, 6, 3, 0, 4, 5, 1, 2],
    #[8, 95, 3, 1, 2, 6, 4, 5, 0, 6, 1, 2, 0, 4, 5, 3],
    #[10, 104, 2, 5, 1, 6, 3, 4, 0, 6, 2, 0, 4, 5, 1, 3],
    #[12, 104, 2, 1, 5, 6, 3, 4, 0, 6, 1, 0, 4, 5, 2, 3],
    #[14, 106, 0, 4, 5, 6, 1, 2, 3, 0, 4, 5, 6, 1, 2, 3],
    #[16, 95, 1, 3, 4, 5, 6, 2, 0, 6, 0, 5, 1, 2, 3, 4],
    #[17, 104, 5, 2, 3, 4, 6, 1, 0, 6, 5, 1, 2, 3, 0, 4],
    #[32, 95, 1, 3, 4, 5, 2, 6, 0, 6, 0, 4, 1, 2, 3, 5],
    #[33, 104, 5, 2, 3, 4, 1, 6, 0, 6, 4, 1, 2, 3, 0, 5],
    #[48, 104, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[49, 106, 4, 0, 1, 2, 5, 6, 3, 1, 2, 3, 6, 0, 4, 5]]
  | 28 => #[
    #[0, 28, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 52, 2, 1, 4, 3, 6, 5, 0, 6, 1, 0, 3, 2, 5, 4],
    #[2, 52, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[3, 57, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[4, 67, 2, 0, 5, 3, 6, 4, 1, 1, 6, 0, 3, 5, 2, 4],
    #[5, 69, 2, 0, 5, 3, 6, 4, 1, 1, 6, 0, 3, 5, 2, 4],
    #[6, 70, 0, 2, 5, 3, 4, 6, 1, 0, 6, 1, 3, 4, 2, 5],
    #[7, 76, 2, 0, 5, 1, 6, 3, 4, 1, 3, 0, 5, 6, 2, 4],
    #[8, 67, 0, 2, 3, 5, 4, 6, 1, 0, 6, 1, 2, 4, 3, 5],
    #[9, 70, 2, 0, 3, 5, 6, 4, 1, 1, 6, 0, 2, 5, 3, 4],
    #[10, 69, 0, 2, 3, 5, 4, 6, 1, 0, 6, 1, 2, 4, 3, 5],
    #[11, 76, 0, 2, 1, 5, 3, 6, 4, 0, 2, 1, 4, 6, 3, 5],
    #[16, 84, 1, 0, 4, 3, 6, 5, 2, 1, 0, 6, 3, 2, 5, 4],
    #[18, 93, 0, 2, 3, 1, 6, 5, 4, 0, 3, 1, 2, 6, 5, 4],
    #[24, 73, 1, 0, 2, 5, 6, 4, 3, 1, 0, 2, 6, 5, 3, 4],
    #[26, 94, 0, 1, 2, 3, 6, 4, 5, 0, 1, 2, 3, 5, 6, 4],
    #[32, 84, 0, 1, 3, 4, 5, 6, 2, 0, 1, 6, 2, 3, 4, 5],
    #[33, 93, 2, 0, 1, 3, 5, 6, 4, 1, 2, 0, 3, 6, 4, 5],
    #[36, 73, 0, 1, 5, 2, 4, 6, 3, 0, 1, 3, 6, 4, 2, 5],
    #[37, 94, 1, 0, 3, 2, 4, 6, 5, 1, 0, 3, 2, 4, 6, 5]]
  | 31 => #[
    #[0, 31, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 69, 4, 3, 2, 1, 6, 5, 0, 6, 3, 2, 1, 0, 5, 4],
    #[2, 69, 3, 4, 1, 2, 5, 6, 0, 6, 2, 3, 0, 1, 4, 5],
    #[4, 69, 2, 1, 4, 3, 6, 5, 0, 6, 1, 0, 3, 2, 5, 4],
    #[5, 75, 3, 0, 5, 2, 6, 4, 1, 1, 6, 3, 0, 5, 2, 4],
    #[6, 76, 1, 3, 4, 2, 5, 6, 0, 6, 0, 3, 1, 2, 4, 5],
    #[8, 69, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[9, 76, 3, 1, 2, 4, 6, 5, 0, 6, 1, 2, 0, 3, 5, 4],
    #[10, 75, 0, 3, 2, 5, 4, 6, 1, 0, 6, 2, 1, 4, 3, 5],
    #[16, 93, 3, 1, 4, 2, 6, 5, 0, 6, 1, 3, 0, 2, 5, 4],
    #[18, 89, 2, 4, 1, 0, 6, 5, 3, 3, 2, 0, 6, 1, 5, 4],
    #[24, 89, 1, 0, 2, 4, 6, 5, 3, 1, 0, 2, 6, 3, 5, 4],
    #[26, 102, 0, 2, 1, 3, 6, 4, 5, 0, 2, 1, 3, 5, 6, 4],
    #[32, 93, 1, 3, 2, 4, 5, 6, 0, 6, 0, 2, 1, 3, 4, 5],
    #[33, 89, 4, 2, 0, 1, 5, 6, 3, 2, 3, 1, 6, 0, 4, 5],
    #[36, 89, 0, 1, 4, 2, 5, 6, 3, 0, 1, 3, 6, 2, 4, 5],
    #[37, 102, 2, 0, 3, 1, 4, 6, 5, 1, 3, 0, 2, 4, 6, 5]]
  | 32 => #[
    #[0, 32, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 71, 4, 1, 2, 3, 6, 5, 0, 6, 1, 2, 3, 0, 5, 4],
    #[2, 71, 1, 4, 2, 3, 5, 6, 0, 6, 0, 2, 3, 1, 4, 5],
    #[4, 70, 1, 2, 4, 3, 5, 6, 0, 6, 0, 1, 3, 2, 4, 5],
    #[5, 76, 3, 0, 5, 2, 6, 4, 1, 1, 6, 3, 0, 5, 2, 4],
    #[6, 76, 0, 3, 5, 2, 4, 6, 1, 0, 6, 3, 1, 4, 2, 5],
    #[8, 70, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[9, 76, 3, 0, 2, 5, 6, 4, 1, 1, 6, 2, 0, 5, 3, 4],
    #[10, 76, 0, 3, 2, 5, 4, 6, 1, 0, 6, 2, 1, 4, 3, 5],
    #[12, 63, 0, 1, 5, 6, 3, 4, 2, 0, 1, 6, 4, 5, 2, 3],
    #[13, 56, 1, 0, 5, 6, 3, 2, 4, 1, 0, 5, 4, 6, 2, 3],
    #[14, 56, 0, 1, 5, 6, 2, 3, 4, 0, 1, 4, 5, 6, 2, 3],
    #[16, 92, 2, 1, 3, 4, 6, 5, 0, 6, 1, 0, 2, 3, 5, 4],
    #[18, 103, 0, 4, 2, 3, 6, 5, 1, 0, 6, 2, 3, 1, 5, 4],
    #[32, 92, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[33, 103, 4, 0, 2, 3, 5, 6, 1, 1, 6, 2, 3, 0, 4, 5],
    #[48, 90, 0, 1, 2, 3, 5, 6, 4, 0, 1, 2, 3, 6, 4, 5]]
  | 33 => #[
    #[0, 33, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[1, 46, 1, 2, 3, 4, 5, 6, 0, 6, 0, 1, 2, 3, 4, 5],
    #[2, 83, 0, 6, 3, 4, 2, 5, 1, 0, 6, 4, 2, 3, 5, 1],
    #[3, 88, 0, 6, 3, 4, 2, 5, 1, 0, 6, 4, 2, 3, 5, 1],
    #[4, 83, 0, 3, 6, 2, 4, 5, 1, 0, 6, 3, 1, 4, 5, 2],
    #[5, 88, 0, 3, 6, 2, 4, 5, 1, 0, 6, 3, 1, 4, 5, 2],
    #[8, 82, 0, 4, 2, 6, 3, 5, 1, 0, 6, 2, 4, 1, 5, 3],
    #[9, 57, 4, 1, 0, 5, 2, 6, 3, 2, 1, 4, 6, 0, 3, 5],
    #[12, 71, 0, 2, 5, 6, 1, 4, 3, 0, 4, 1, 6, 5, 2, 3],
    #[13, 76, 2, 1, 3, 5, 0, 4, 6, 4, 1, 0, 2, 5, 3, 6],
    #[16, 82, 0, 2, 4, 3, 6, 5, 1, 0, 6, 1, 3, 2, 5, 4],
    #[17, 57, 4, 0, 1, 2, 5, 6, 3, 1, 2, 3, 6, 0, 4, 5],
    #[18, 71, 0, 5, 2, 1, 6, 4, 3, 0, 3, 2, 6, 5, 1, 4],
    #[19, 76, 2, 3, 1, 0, 5, 4, 6, 3, 2, 0, 1, 5, 4, 6],
    #[24, 70, 0, 1, 2, 5, 6, 4, 3, 0, 1, 2, 6, 5, 3, 4],
    #[25, 63, 2, 0, 1, 3, 4, 5, 6, 1, 2, 0, 3, 4, 5, 6],
    #[32, 96, 0, 2, 3, 4, 5, 6, 1, 0, 6, 1, 2, 3, 4, 5],
    #[34, 92, 0, 5, 1, 3, 2, 6, 4, 0, 2, 4, 3, 6, 1, 5],
    #[36, 92, 0, 1, 5, 2, 3, 6, 4, 0, 1, 3, 4, 6, 2, 5]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_9 : selectedParentCheck 6 107 9 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_14 : selectedParentCheck 6 107 14 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_15 : selectedParentCheck 6 107 15 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_16 : selectedParentCheck 6 107 16 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_18 : selectedParentCheck 6 107 18 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_19 : selectedParentCheck 6 107 19 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_20 : selectedParentCheck 6 107 20 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_21 : selectedParentCheck 6 107 21 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_23 : selectedParentCheck 6 107 23 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 23) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_24 : selectedParentCheck 6 107 24 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 24) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_25 : selectedParentCheck 6 107 25 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 25) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_28 : selectedParentCheck 6 107 28 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 28) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_31 : selectedParentCheck 6 107 31 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 31) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_32 : selectedParentCheck 6 107 32 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 32) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck6_33 : selectedParentCheck 6 107 33 atlasLevel6Rows atlasLevel7Rows (selectedEntries6 33) = true := by
  decide +kernel

private theorem selectedChecks6 (i : Nat) (hi : i ∈ residualAtlasGood6) :
    selectedParentCheck 6 107 i atlasLevel6Rows atlasLevel7Rows (selectedEntries6 i) = true := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selectedCheck6_9
  · exact selectedCheck6_14
  · exact selectedCheck6_15
  · exact selectedCheck6_16
  · exact selectedCheck6_18
  · exact selectedCheck6_19
  · exact selectedCheck6_20
  · exact selectedCheck6_21
  · exact selectedCheck6_23
  · exact selectedCheck6_24
  · exact selectedCheck6_25
  · exact selectedCheck6_28
  · exact selectedCheck6_31
  · exact selectedCheck6_32
  · exact selectedCheck6_33

private theorem selectedCoverage7 (G : SimpleGraph (Fin 7))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := 7) (m := 107) atlasLevel7Rows ∧
      Nonempty (G ≃g Q) :=
  selectedAtlasExtension (N := 38) atlasLevel6Rows atlasLevel7Rows residualAtlasGood6 selectedEntries6 (by decide)
    residual_atlas_cover_6 selectedChecks6 G hTri hFree

theorem residual_atlas_cover_7 (G : SimpleGraph (Fin 7))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 107, i.val ∈ residualAtlasGood7 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel7Rows residualAtlasGood7 witnesses7
    atlas_witnesses_7 (selectedCoverage7 G hTri hFree) hFree

def residualAtlasGood8 : List Nat := [211, 215, 243]

private def witnesses8 : Array Nat := #[
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 23, 23, 23, 23, 23, 15,
  39, 15, 15, 15, 15, 71, 15, 15, 15, 15, 15, 23, 23, 15, 15, 15, 15, 15, 43, 27,
  75, 27, 27, 27, 27, 27, 75, 27, 27, 23, 39, 71, 23, 23, 23, 51, 51, 147, 51, 15,
  15, 15, 15, 43, 135, 15, 15, 15, 15, 23, 23, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 43, 27, 27, 39, 23, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 39, 15, 27, 15, 15, 85, 53, 149, 53, 149, 77, 101, 29, 29, 29, 197, 197, 29,
  29, 29, 29, 29, 149, 53, 77, 29, 29, 29, 29, 141, 29, 29, 197, 197, 85, 149, 29, 29,
  101, 149, 53, 141, 149, 141, 29, 197, 75, 27, 147, 51, 51, 147, 51, 147, 43, 27, 27, 27,
  139, 139, 43, 27, 27, 27, 75, 27, 27, 99, 153, 153, 57, 105, 57, 57, 46, 89, 57, 153,
  57, 153, 23, 71, 71, 39, 39, 195, 135, 23, 23, 135, 135, 195, 23, 23, 163, 71, 23, 23,
  23, 23, 39, 23, 113, 197, 101, 195, 113, 60, 113, 0, 195, 51, 113, 0, 60, 15, 15, 15,
  15, 15, 15, 15, 135, 135, 15, 15, 15, 15, 15, 15, 15, 15, 15, 163, 15, 15, 15, 15,
  15, 15, 105, 0, 141, 165, 45, 77, 195, 225, 225, 225, 147, 195, 15, 15, 15, 15, 15, 15,
  139, 27, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 139, 27, 27, 27, 15, 15, 23, 23,
  23, 15, 15, 15, 15, 15, 27, 15, 15, 29, 29, 197, 29, 147, 89, 195, 147, 71, 15, 15,
  15, 15, 15, 71, 197, 15, 197, 51, 135, 27, 39, 39, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 27, 39, 39, 15, 27, 23, 23, 23, 15, 39, 15, 15, 15, 15, 15, 15, 15, 39,
  23, 15, 141, 57, 57, 149, 149, 53, 165, 165, 29, 29, 153, 51, 153, 15, 15, 15, 102, 15,
  15, 51, 51, 99, 99, 99, 99, 75, 15, 15, 15, 15, 27, 27, 39, 15, 39, 39, 23, 23,
  23, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 27, 39, 15, 27, 15, 15, 113,
  71, 23, 15, 15, 15, 27, 39, 15, 15, 15]

private abbrev witnessAtEight (i : Nat) : Prop :=
  i ∉ residualAtlasGood8 → AtlasFourWitness (atlasLevel8Rows[i]?.getD #[]) 8 (witnesses8[i]?.getD 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval0 : ∀ j : Fin 16, witnessAtEight (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval16 : ∀ j : Fin 16, witnessAtEight (16 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval32 : ∀ j : Fin 16, witnessAtEight (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval48 : ∀ j : Fin 16, witnessAtEight (48 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval64 : ∀ j : Fin 16, witnessAtEight (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval80 : ∀ j : Fin 16, witnessAtEight (80 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval96 : ∀ j : Fin 16, witnessAtEight (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval112 : ∀ j : Fin 16, witnessAtEight (112 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval128 : ∀ j : Fin 16, witnessAtEight (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval144 : ∀ j : Fin 16, witnessAtEight (144 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval160 : ∀ j : Fin 16, witnessAtEight (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval176 : ∀ j : Fin 16, witnessAtEight (176 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval192 : ∀ j : Fin 16, witnessAtEight (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval208 : ∀ j : Fin 16, witnessAtEight (208 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval224 : ∀ j : Fin 16, witnessAtEight (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval240 : ∀ j : Fin 16, witnessAtEight (240 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval256 : ∀ j : Fin 16, witnessAtEight (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval272 : ∀ j : Fin 16, witnessAtEight (272 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval288 : ∀ j : Fin 16, witnessAtEight (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval304 : ∀ j : Fin 16, witnessAtEight (304 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval320 : ∀ j : Fin 16, witnessAtEight (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval336 : ∀ j : Fin 16, witnessAtEight (336 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval352 : ∀ j : Fin 16, witnessAtEight (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval368 : ∀ j : Fin 16, witnessAtEight (368 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval384 : ∀ j : Fin 16, witnessAtEight (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witnessInterval400 : ∀ j : Fin 10, witnessAtEight (400 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem atlas_witnesses_8 :
    ∀ i : Fin 410, i.val ∉ residualAtlasGood8 →
      AtlasFourWitness (atlasLevel8Rows[i.val]?.getD #[]) 8 (witnesses8[i.val]?.getD 0) := by
  intro i hi
  have hPoint : witnessAtEight i.val := by
    by_cases h16 : i.val < 16
    · let j : Fin 16 := ⟨i.val - 0, by omega⟩
      have hIndex : 0 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval0 j
    by_cases h32 : i.val < 32
    · let j : Fin 16 := ⟨i.val - 16, by omega⟩
      have hIndex : 16 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval16 j
    by_cases h48 : i.val < 48
    · let j : Fin 16 := ⟨i.val - 32, by omega⟩
      have hIndex : 32 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval32 j
    by_cases h64 : i.val < 64
    · let j : Fin 16 := ⟨i.val - 48, by omega⟩
      have hIndex : 48 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval48 j
    by_cases h80 : i.val < 80
    · let j : Fin 16 := ⟨i.val - 64, by omega⟩
      have hIndex : 64 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval64 j
    by_cases h96 : i.val < 96
    · let j : Fin 16 := ⟨i.val - 80, by omega⟩
      have hIndex : 80 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval80 j
    by_cases h112 : i.val < 112
    · let j : Fin 16 := ⟨i.val - 96, by omega⟩
      have hIndex : 96 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval96 j
    by_cases h128 : i.val < 128
    · let j : Fin 16 := ⟨i.val - 112, by omega⟩
      have hIndex : 112 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval112 j
    by_cases h144 : i.val < 144
    · let j : Fin 16 := ⟨i.val - 128, by omega⟩
      have hIndex : 128 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval128 j
    by_cases h160 : i.val < 160
    · let j : Fin 16 := ⟨i.val - 144, by omega⟩
      have hIndex : 144 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval144 j
    by_cases h176 : i.val < 176
    · let j : Fin 16 := ⟨i.val - 160, by omega⟩
      have hIndex : 160 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval160 j
    by_cases h192 : i.val < 192
    · let j : Fin 16 := ⟨i.val - 176, by omega⟩
      have hIndex : 176 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval176 j
    by_cases h208 : i.val < 208
    · let j : Fin 16 := ⟨i.val - 192, by omega⟩
      have hIndex : 192 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval192 j
    by_cases h224 : i.val < 224
    · let j : Fin 16 := ⟨i.val - 208, by omega⟩
      have hIndex : 208 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval208 j
    by_cases h240 : i.val < 240
    · let j : Fin 16 := ⟨i.val - 224, by omega⟩
      have hIndex : 224 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval224 j
    by_cases h256 : i.val < 256
    · let j : Fin 16 := ⟨i.val - 240, by omega⟩
      have hIndex : 240 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval240 j
    by_cases h272 : i.val < 272
    · let j : Fin 16 := ⟨i.val - 256, by omega⟩
      have hIndex : 256 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval256 j
    by_cases h288 : i.val < 288
    · let j : Fin 16 := ⟨i.val - 272, by omega⟩
      have hIndex : 272 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval272 j
    by_cases h304 : i.val < 304
    · let j : Fin 16 := ⟨i.val - 288, by omega⟩
      have hIndex : 288 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval288 j
    by_cases h320 : i.val < 320
    · let j : Fin 16 := ⟨i.val - 304, by omega⟩
      have hIndex : 304 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval304 j
    by_cases h336 : i.val < 336
    · let j : Fin 16 := ⟨i.val - 320, by omega⟩
      have hIndex : 320 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval320 j
    by_cases h352 : i.val < 352
    · let j : Fin 16 := ⟨i.val - 336, by omega⟩
      have hIndex : 336 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval336 j
    by_cases h368 : i.val < 368
    · let j : Fin 16 := ⟨i.val - 352, by omega⟩
      have hIndex : 352 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval352 j
    by_cases h384 : i.val < 384
    · let j : Fin 16 := ⟨i.val - 368, by omega⟩
      have hIndex : 368 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval368 j
    by_cases h400 : i.val < 400
    · let j : Fin 16 := ⟨i.val - 384, by omega⟩
      have hIndex : 384 + j.val = i.val := by dsimp [j]; omega
      simpa only [hIndex] using witnessInterval384 j
    let j : Fin 10 := ⟨i.val - 400, by omega⟩
    have hIndex : 400 + j.val = i.val := by dsimp [j]; omega
    simpa only [hIndex] using witnessInterval400 j
  exact hPoint hi

private def selectedEntries7 : Nat → Array (Array Nat)
  | 40 => #[
    #[0, 40, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 148, 2, 0, 3, 4, 5, 6, 7, 1, 1, 7, 0, 2, 3, 4, 5, 6],
    #[2, 148, 0, 2, 3, 4, 5, 6, 7, 1, 0, 7, 1, 2, 3, 4, 5, 6],
    #[4, 126, 0, 1, 7, 5, 6, 3, 4, 2, 0, 1, 7, 5, 6, 3, 4, 2],
    #[5, 136, 1, 0, 7, 5, 6, 2, 3, 4, 1, 0, 5, 6, 7, 3, 4, 2],
    #[6, 136, 0, 1, 7, 5, 6, 2, 3, 4, 0, 1, 5, 6, 7, 3, 4, 2],
    #[8, 126, 0, 1, 5, 7, 3, 6, 4, 2, 0, 1, 7, 4, 6, 2, 5, 3],
    #[9, 136, 1, 0, 5, 7, 2, 6, 3, 4, 1, 0, 4, 6, 7, 2, 5, 3],
    #[10, 136, 0, 1, 5, 7, 2, 6, 3, 4, 0, 1, 4, 6, 7, 2, 5, 3],
    #[16, 126, 0, 1, 5, 3, 7, 4, 6, 2, 0, 1, 7, 3, 5, 2, 6, 4],
    #[17, 136, 1, 0, 5, 2, 7, 3, 6, 4, 1, 0, 3, 5, 7, 2, 6, 4],
    #[18, 136, 0, 1, 5, 2, 7, 3, 6, 4, 0, 1, 3, 5, 7, 2, 6, 4],
    #[24, 125, 0, 1, 4, 6, 7, 2, 3, 5, 0, 1, 5, 6, 2, 7, 3, 4],
    #[25, 141, 1, 0, 4, 5, 6, 2, 3, 7, 1, 0, 5, 6, 2, 3, 4, 7],
    #[26, 141, 0, 1, 4, 5, 6, 2, 3, 7, 0, 1, 5, 6, 2, 3, 4, 7],
    #[32, 126, 0, 1, 3, 5, 4, 7, 6, 2, 0, 1, 7, 2, 4, 3, 6, 5],
    #[33, 136, 1, 0, 2, 5, 3, 7, 6, 4, 1, 0, 2, 4, 7, 3, 6, 5],
    #[34, 136, 0, 1, 2, 5, 3, 7, 6, 4, 0, 1, 2, 4, 7, 3, 6, 5],
    #[36, 125, 0, 1, 6, 4, 2, 7, 3, 5, 0, 1, 4, 6, 3, 7, 2, 5],
    #[37, 141, 1, 0, 5, 4, 2, 6, 3, 7, 1, 0, 4, 6, 3, 2, 5, 7],
    #[38, 141, 0, 1, 5, 4, 2, 6, 3, 7, 0, 1, 4, 6, 3, 2, 5, 7],
    #[48, 125, 0, 1, 2, 3, 6, 7, 4, 5, 0, 1, 2, 3, 6, 7, 4, 5],
    #[49, 141, 1, 0, 2, 3, 5, 6, 4, 7, 1, 0, 2, 3, 6, 4, 5, 7],
    #[50, 141, 0, 1, 2, 3, 5, 6, 4, 7, 0, 1, 2, 3, 6, 4, 5, 7],
    #[64, 126, 0, 1, 3, 4, 5, 6, 7, 2, 0, 1, 7, 2, 3, 4, 5, 6],
    #[65, 136, 1, 0, 2, 3, 5, 6, 7, 4, 1, 0, 2, 3, 7, 4, 5, 6],
    #[66, 136, 0, 1, 2, 3, 5, 6, 7, 4, 0, 1, 2, 3, 7, 4, 5, 6],
    #[68, 125, 0, 1, 6, 2, 4, 3, 7, 5, 0, 1, 3, 5, 4, 7, 2, 6],
    #[69, 141, 1, 0, 5, 2, 4, 3, 6, 7, 1, 0, 3, 5, 4, 2, 6, 7],
    #[70, 141, 0, 1, 5, 2, 4, 3, 6, 7, 0, 1, 3, 5, 4, 2, 6, 7],
    #[72, 125, 0, 1, 2, 6, 3, 4, 7, 5, 0, 1, 2, 4, 5, 7, 3, 6],
    #[73, 141, 1, 0, 2, 5, 3, 4, 6, 7, 1, 0, 2, 4, 5, 3, 6, 7],
    #[74, 141, 0, 1, 2, 5, 3, 4, 6, 7, 0, 1, 2, 4, 5, 3, 6, 7]]
  | 46 => #[
    #[0, 46, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 136, 1, 4, 2, 3, 5, 6, 7, 0, 7, 0, 2, 3, 1, 4, 5, 6],
    #[2, 310, 0, 6, 2, 3, 4, 5, 7, 1, 0, 7, 2, 3, 4, 5, 1, 6],
    #[4, 162, 0, 2, 6, 3, 5, 4, 7, 1, 0, 7, 1, 3, 5, 4, 2, 6],
    #[5, 176, 0, 1, 7, 4, 5, 3, 6, 2, 0, 1, 7, 5, 3, 4, 6, 2],
    #[6, 274, 0, 5, 6, 1, 4, 2, 7, 3, 0, 3, 5, 7, 4, 1, 2, 6],
    #[8, 162, 0, 2, 3, 6, 4, 5, 7, 1, 0, 7, 1, 2, 4, 5, 3, 6],
    #[9, 176, 0, 1, 4, 7, 3, 5, 6, 2, 0, 1, 7, 4, 2, 5, 6, 3],
    #[10, 274, 0, 5, 1, 6, 2, 4, 7, 3, 0, 2, 4, 7, 5, 1, 3, 6],
    #[16, 161, 0, 2, 4, 3, 6, 5, 7, 1, 0, 7, 1, 3, 2, 5, 4, 6],
    #[17, 209, 0, 2, 5, 1, 7, 4, 6, 3, 0, 3, 1, 7, 5, 2, 6, 4],
    #[18, 252, 0, 5, 2, 1, 6, 3, 7, 4, 0, 3, 2, 5, 7, 1, 4, 6],
    #[24, 139, 0, 1, 3, 5, 7, 2, 6, 4, 0, 1, 5, 2, 7, 3, 6, 4],
    #[25, 247, 1, 0, 3, 5, 7, 2, 4, 6, 1, 0, 5, 2, 6, 3, 7, 4],
    #[26, 192, 0, 3, 2, 4, 6, 1, 5, 7, 0, 5, 2, 1, 3, 6, 4, 7],
    #[32, 161, 0, 2, 3, 4, 5, 6, 7, 1, 0, 7, 1, 2, 3, 4, 5, 6],
    #[33, 209, 0, 2, 1, 5, 4, 7, 6, 3, 0, 2, 1, 7, 4, 3, 6, 5],
    #[34, 252, 0, 5, 1, 2, 3, 6, 7, 4, 0, 2, 3, 4, 7, 1, 5, 6],
    #[36, 139, 0, 1, 5, 3, 2, 7, 6, 4, 0, 1, 4, 3, 7, 2, 6, 5],
    #[37, 247, 1, 0, 5, 3, 2, 7, 4, 6, 1, 0, 4, 3, 6, 2, 7, 5],
    #[38, 192, 0, 3, 4, 2, 1, 6, 5, 7, 0, 4, 3, 1, 2, 6, 5, 7],
    #[48, 141, 0, 1, 2, 3, 5, 6, 7, 4, 0, 1, 2, 3, 7, 4, 5, 6],
    #[49, 243, 0, 1, 2, 3, 6, 7, 5, 4, 0, 1, 2, 3, 7, 6, 4, 5],
    #[50, 187, 0, 3, 1, 2, 4, 5, 6, 7, 0, 2, 3, 1, 4, 5, 6, 7],
    #[64, 166, 0, 2, 3, 4, 5, 6, 7, 1, 0, 7, 1, 2, 3, 4, 5, 6],
    #[65, 204, 2, 5, 0, 1, 3, 4, 7, 6, 2, 3, 0, 4, 5, 1, 7, 6],
    #[68, 142, 0, 1, 6, 2, 4, 3, 7, 5, 0, 1, 3, 5, 4, 7, 2, 6],
    #[69, 294, 1, 3, 5, 0, 4, 2, 7, 6, 3, 0, 5, 1, 4, 2, 7, 6],
    #[72, 142, 0, 1, 2, 6, 3, 4, 7, 5, 0, 1, 2, 4, 5, 7, 3, 6],
    #[73, 294, 1, 3, 0, 5, 2, 4, 7, 6, 2, 0, 4, 1, 5, 3, 7, 6]]
  | 55 => #[
    #[0, 55, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 361, 7, 5, 6, 3, 4, 1, 2, 0, 7, 5, 6, 3, 4, 1, 2, 0],
    #[2, 361, 5, 7, 3, 6, 1, 4, 2, 0, 7, 4, 6, 2, 5, 0, 3, 1],
    #[4, 361, 5, 3, 7, 1, 6, 2, 4, 0, 7, 3, 5, 1, 6, 0, 4, 2],
    #[6, 174, 4, 6, 7, 2, 3, 0, 1, 5, 5, 6, 3, 4, 0, 7, 1, 2],
    #[8, 361, 3, 5, 1, 7, 2, 6, 4, 0, 7, 2, 4, 0, 6, 1, 5, 3],
    #[9, 174, 6, 4, 2, 7, 0, 3, 1, 5, 4, 6, 2, 5, 1, 7, 0, 3],
    #[12, 176, 3, 4, 6, 7, 1, 2, 0, 5, 6, 4, 5, 0, 1, 7, 2, 3],
    #[16, 361, 3, 1, 5, 2, 7, 4, 6, 0, 7, 1, 3, 0, 5, 2, 6, 4],
    #[17, 174, 6, 2, 4, 0, 7, 1, 3, 5, 3, 5, 1, 6, 2, 7, 0, 4],
    #[18, 176, 3, 6, 4, 1, 7, 0, 2, 5, 5, 3, 6, 0, 2, 7, 1, 4],
    #[24, 176, 0, 1, 2, 6, 7, 3, 4, 5, 0, 1, 2, 5, 6, 7, 3, 4],
    #[25, 244, 6, 2, 3, 4, 5, 0, 1, 7, 5, 6, 1, 2, 3, 4, 0, 7],
    #[32, 361, 1, 3, 2, 5, 4, 7, 6, 0, 7, 0, 2, 1, 4, 3, 6, 5],
    #[33, 176, 6, 3, 1, 4, 0, 7, 2, 5, 4, 2, 6, 1, 3, 7, 0, 5],
    #[34, 174, 2, 6, 0, 4, 1, 7, 3, 5, 2, 4, 0, 6, 3, 7, 1, 5],
    #[36, 176, 1, 0, 6, 2, 3, 7, 4, 5, 1, 0, 3, 4, 6, 7, 2, 5],
    #[38, 244, 2, 6, 4, 3, 0, 5, 1, 7, 4, 6, 0, 3, 2, 5, 1, 7],
    #[48, 174, 0, 1, 2, 3, 6, 7, 4, 5, 0, 1, 2, 3, 6, 7, 4, 5],
    #[49, 244, 4, 0, 2, 1, 6, 5, 3, 7, 1, 3, 2, 6, 0, 5, 4, 7],
    #[50, 244, 0, 4, 1, 2, 5, 6, 3, 7, 0, 2, 3, 6, 1, 4, 5, 7],
    #[64, 361, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[65, 176, 6, 1, 3, 0, 4, 2, 7, 5, 3, 1, 5, 2, 4, 7, 0, 6],
    #[66, 176, 1, 6, 0, 3, 2, 4, 7, 5, 2, 0, 4, 3, 5, 7, 1, 6],
    #[68, 174, 2, 0, 6, 1, 4, 3, 7, 5, 1, 3, 0, 5, 4, 7, 2, 6],
    #[70, 244, 2, 4, 6, 0, 3, 1, 5, 7, 3, 5, 0, 4, 1, 6, 2, 7],
    #[72, 174, 0, 2, 1, 6, 3, 4, 7, 5, 0, 2, 1, 4, 5, 7, 3, 6],
    #[73, 244, 4, 2, 0, 6, 1, 3, 5, 7, 2, 4, 1, 5, 0, 6, 3, 7],
    #[76, 244, 0, 1, 4, 5, 2, 3, 6, 7, 0, 1, 4, 5, 2, 3, 6, 7]]
  | 56 => #[
    #[0, 56, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 135, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[2, 393, 1, 7, 2, 5, 6, 3, 4, 0, 7, 0, 2, 5, 6, 3, 4, 1],
    #[4, 393, 1, 2, 7, 3, 4, 5, 6, 0, 7, 0, 1, 3, 4, 5, 6, 2],
    #[6, 406, 0, 6, 7, 2, 5, 3, 4, 1, 0, 7, 3, 5, 6, 4, 1, 2],
    #[8, 363, 1, 3, 2, 7, 4, 5, 6, 0, 7, 0, 2, 1, 4, 5, 6, 3],
    #[9, 399, 1, 4, 2, 7, 3, 5, 6, 0, 7, 0, 2, 4, 1, 5, 6, 3],
    #[12, 353, 0, 2, 6, 7, 3, 4, 5, 1, 0, 7, 1, 4, 5, 6, 2, 3],
    #[16, 363, 1, 3, 2, 4, 7, 5, 6, 0, 7, 0, 2, 1, 3, 5, 6, 4],
    #[17, 399, 1, 4, 2, 3, 7, 5, 6, 0, 7, 0, 2, 3, 1, 5, 6, 4],
    #[20, 353, 0, 2, 6, 3, 7, 4, 5, 1, 0, 7, 1, 3, 5, 6, 2, 4],
    #[24, 213, 0, 3, 2, 6, 7, 4, 5, 1, 0, 7, 2, 1, 5, 6, 3, 4],
    #[25, 216, 0, 2, 1, 6, 7, 4, 5, 3, 0, 2, 1, 7, 5, 6, 3, 4],
    #[28, 292, 0, 1, 5, 6, 7, 2, 3, 4, 0, 1, 5, 6, 7, 2, 3, 4],
    #[32, 363, 1, 2, 3, 5, 6, 7, 4, 0, 7, 0, 1, 2, 6, 3, 4, 5],
    #[33, 399, 1, 2, 4, 5, 6, 7, 3, 0, 7, 0, 1, 6, 2, 3, 4, 5],
    #[34, 353, 0, 6, 2, 4, 5, 7, 3, 1, 0, 7, 2, 6, 3, 4, 1, 5],
    #[64, 363, 1, 2, 3, 5, 6, 4, 7, 0, 7, 0, 1, 2, 5, 3, 4, 6],
    #[65, 399, 1, 2, 4, 5, 6, 3, 7, 0, 7, 0, 1, 5, 2, 3, 4, 6],
    #[66, 353, 0, 6, 2, 4, 5, 3, 7, 1, 0, 7, 2, 5, 3, 4, 1, 6],
    #[96, 213, 0, 2, 3, 4, 5, 6, 7, 1, 0, 7, 1, 2, 3, 4, 5, 6],
    #[97, 216, 0, 1, 2, 4, 5, 6, 7, 3, 0, 1, 2, 7, 3, 4, 5, 6],
    #[98, 292, 0, 5, 1, 2, 3, 6, 7, 4, 0, 2, 3, 4, 7, 1, 5, 6]]
  | 57 => #[
    #[0, 57, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 273, 5, 3, 4, 1, 2, 6, 7, 0, 7, 3, 4, 1, 2, 0, 5, 6],
    #[2, 260, 1, 5, 2, 4, 3, 7, 6, 0, 7, 0, 2, 4, 3, 1, 6, 5],
    #[4, 260, 1, 2, 5, 3, 4, 6, 7, 0, 7, 0, 1, 3, 4, 2, 5, 6],
    #[6, 342, 2, 4, 5, 0, 1, 6, 7, 3, 3, 4, 0, 7, 1, 2, 5, 6],
    #[8, 252, 1, 3, 2, 5, 4, 7, 6, 0, 7, 0, 2, 1, 4, 3, 6, 5],
    #[9, 300, 4, 2, 0, 6, 3, 7, 5, 1, 2, 7, 1, 4, 0, 6, 3, 5],
    #[10, 244, 0, 4, 1, 6, 3, 7, 5, 2, 0, 2, 7, 4, 1, 6, 3, 5],
    #[12, 247, 0, 1, 4, 5, 3, 6, 7, 2, 0, 1, 7, 4, 2, 3, 5, 6],
    #[14, 248, 0, 4, 2, 5, 1, 7, 3, 6, 0, 4, 2, 6, 1, 3, 7, 5],
    #[16, 252, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[17, 300, 4, 0, 2, 3, 6, 5, 7, 1, 1, 7, 2, 3, 0, 5, 4, 6],
    #[18, 247, 0, 4, 1, 3, 5, 7, 6, 2, 0, 2, 7, 3, 1, 4, 6, 5],
    #[20, 244, 0, 1, 4, 3, 6, 5, 7, 2, 0, 1, 7, 3, 2, 5, 4, 6],
    #[22, 248, 0, 2, 4, 1, 5, 3, 7, 6, 0, 3, 1, 5, 2, 4, 7, 6],
    #[32, 364, 1, 4, 2, 5, 3, 7, 6, 0, 7, 0, 2, 4, 1, 3, 6, 5],
    #[33, 350, 5, 3, 2, 1, 0, 7, 6, 4, 4, 3, 2, 1, 7, 0, 6, 5],
    #[36, 294, 0, 2, 5, 3, 1, 7, 6, 4, 0, 4, 1, 3, 7, 2, 6, 5],
    #[48, 177, 0, 2, 1, 3, 5, 7, 6, 4, 0, 2, 1, 3, 7, 4, 6, 5],
    #[49, 297, 3, 1, 0, 2, 4, 7, 5, 6, 2, 1, 3, 0, 4, 6, 7, 5],
    #[52, 206, 0, 1, 3, 2, 4, 7, 5, 6, 0, 1, 3, 2, 4, 6, 7, 5],
    #[64, 364, 1, 2, 4, 3, 5, 6, 7, 0, 7, 0, 1, 3, 2, 4, 5, 6],
    #[65, 350, 5, 2, 3, 0, 1, 6, 7, 4, 3, 4, 1, 2, 7, 0, 5, 6],
    #[66, 294, 0, 5, 2, 1, 3, 6, 7, 4, 0, 3, 2, 4, 7, 1, 5, 6],
    #[72, 177, 0, 1, 2, 5, 3, 6, 7, 4, 0, 1, 2, 4, 7, 3, 5, 6],
    #[73, 297, 3, 0, 1, 4, 2, 5, 7, 6, 1, 2, 4, 0, 3, 5, 7, 6],
    #[74, 206, 0, 3, 1, 4, 2, 5, 7, 6, 0, 2, 4, 1, 3, 5, 7, 6]]
  | 63 => #[
    #[0, 63, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 188, 3, 1, 2, 7, 4, 5, 6, 0, 7, 1, 2, 0, 4, 5, 6, 3],
    #[2, 188, 1, 3, 2, 4, 7, 5, 6, 0, 7, 0, 2, 1, 3, 5, 6, 4],
    #[4, 187, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[5, 207, 2, 0, 4, 5, 3, 6, 7, 1, 1, 7, 0, 4, 2, 3, 5, 6],
    #[6, 207, 0, 2, 4, 3, 5, 6, 7, 1, 0, 7, 1, 3, 2, 4, 5, 6],
    #[8, 365, 2, 1, 3, 7, 4, 5, 6, 0, 7, 1, 0, 2, 4, 5, 6, 3],
    #[10, 303, 1, 3, 0, 7, 6, 4, 5, 2, 2, 0, 7, 1, 5, 6, 4, 3],
    #[12, 206, 1, 0, 4, 7, 3, 5, 6, 2, 1, 0, 7, 4, 2, 5, 6, 3],
    #[14, 399, 0, 1, 3, 7, 2, 5, 6, 4, 0, 1, 4, 2, 7, 5, 6, 3],
    #[16, 365, 1, 2, 3, 4, 7, 5, 6, 0, 7, 0, 1, 2, 3, 5, 6, 4],
    #[17, 303, 3, 1, 0, 6, 7, 4, 5, 2, 2, 1, 7, 0, 5, 6, 3, 4],
    #[20, 206, 0, 1, 4, 3, 7, 5, 6, 2, 0, 1, 7, 3, 2, 5, 6, 4],
    #[21, 399, 1, 0, 3, 2, 7, 5, 6, 4, 1, 0, 3, 2, 7, 5, 6, 4],
    #[24, 343, 0, 1, 2, 6, 7, 4, 5, 3, 0, 1, 2, 7, 5, 6, 3, 4],
    #[28, 344, 0, 1, 2, 6, 7, 3, 4, 5, 0, 1, 2, 5, 6, 7, 3, 4],
    #[32, 367, 1, 2, 3, 5, 6, 7, 4, 0, 7, 0, 1, 2, 6, 3, 4, 5],
    #[33, 297, 3, 0, 2, 6, 5, 7, 4, 1, 1, 7, 2, 0, 6, 4, 3, 5],
    #[34, 297, 0, 3, 2, 5, 6, 7, 4, 1, 0, 7, 2, 1, 6, 3, 4, 5],
    #[64, 367, 1, 2, 3, 5, 6, 4, 7, 0, 7, 0, 1, 2, 5, 3, 4, 6],
    #[65, 297, 3, 0, 2, 6, 5, 4, 7, 1, 1, 7, 2, 0, 5, 4, 3, 6],
    #[66, 297, 0, 3, 2, 5, 6, 4, 7, 1, 0, 7, 2, 1, 5, 3, 4, 6],
    #[96, 246, 0, 1, 2, 4, 5, 6, 7, 3, 0, 1, 2, 7, 3, 4, 5, 6],
    #[97, 213, 2, 0, 1, 4, 3, 6, 7, 5, 1, 2, 0, 4, 3, 7, 5, 6],
    #[98, 213, 0, 2, 1, 3, 4, 6, 7, 5, 0, 2, 1, 3, 4, 7, 5, 6]]
  | 70 => #[
    #[0, 70, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 141, 1, 2, 3, 4, 7, 5, 6, 0, 7, 0, 1, 2, 3, 5, 6, 4],
    #[2, 228, 1, 4, 2, 3, 5, 7, 6, 0, 7, 0, 2, 3, 1, 4, 6, 5],
    #[3, 247, 1, 4, 2, 3, 6, 7, 5, 0, 7, 0, 2, 3, 1, 6, 4, 5],
    #[4, 228, 1, 2, 4, 3, 5, 6, 7, 0, 7, 0, 1, 3, 2, 4, 5, 6],
    #[5, 247, 1, 2, 4, 3, 6, 5, 7, 0, 7, 0, 1, 3, 2, 5, 4, 6],
    #[8, 225, 0, 2, 3, 5, 4, 6, 7, 1, 0, 7, 1, 2, 4, 3, 5, 6],
    #[9, 243, 0, 2, 3, 5, 4, 6, 7, 1, 0, 7, 1, 2, 4, 3, 5, 6],
    #[10, 192, 0, 4, 1, 6, 3, 7, 5, 2, 0, 2, 7, 4, 1, 6, 3, 5],
    #[11, 211, 0, 5, 1, 7, 2, 6, 4, 3, 0, 2, 4, 7, 6, 1, 5, 3],
    #[12, 192, 0, 1, 4, 6, 3, 5, 7, 2, 0, 1, 7, 4, 2, 5, 3, 6],
    #[13, 211, 0, 1, 5, 7, 2, 4, 6, 3, 0, 1, 4, 7, 5, 2, 6, 3],
    #[16, 378, 0, 2, 3, 4, 7, 5, 6, 1, 0, 7, 1, 2, 3, 5, 6, 4],
    #[18, 369, 0, 4, 1, 2, 7, 6, 5, 3, 0, 2, 3, 7, 1, 6, 5, 4],
    #[20, 369, 0, 1, 4, 2, 7, 5, 6, 3, 0, 1, 3, 7, 2, 5, 6, 4],
    #[24, 367, 0, 1, 2, 4, 7, 5, 6, 3, 0, 1, 2, 7, 3, 5, 6, 4],
    #[26, 363, 0, 2, 1, 4, 7, 5, 3, 6, 0, 2, 1, 6, 3, 5, 7, 4],
    #[28, 363, 0, 1, 2, 4, 7, 3, 5, 6, 0, 1, 2, 5, 3, 6, 7, 4],
    #[32, 280, 0, 3, 2, 4, 5, 7, 6, 1, 0, 7, 2, 1, 3, 4, 6, 5],
    #[33, 294, 1, 2, 0, 4, 6, 7, 5, 3, 2, 0, 1, 7, 3, 6, 4, 5],
    #[36, 240, 0, 1, 5, 3, 4, 7, 6, 2, 0, 1, 7, 3, 4, 2, 6, 5],
    #[37, 358, 0, 2, 4, 1, 5, 7, 3, 6, 0, 3, 1, 6, 2, 4, 7, 5],
    #[64, 280, 0, 2, 3, 4, 5, 6, 7, 1, 0, 7, 1, 2, 3, 4, 5, 6],
    #[65, 294, 1, 0, 2, 4, 6, 5, 7, 3, 1, 0, 2, 7, 3, 5, 4, 6],
    #[66, 240, 0, 5, 1, 3, 4, 6, 7, 2, 0, 2, 7, 3, 4, 1, 5, 6],
    #[67, 358, 0, 4, 2, 1, 5, 3, 7, 6, 0, 3, 2, 5, 1, 4, 7, 6],
    #[96, 275, 0, 1, 2, 3, 5, 6, 7, 4, 0, 1, 2, 3, 7, 4, 5, 6],
    #[97, 343, 2, 0, 1, 3, 4, 6, 7, 5, 1, 2, 0, 3, 4, 7, 5, 6]]
  | 76 => #[
    #[0, 76, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 196, 3, 1, 2, 4, 5, 6, 7, 0, 7, 1, 2, 0, 3, 4, 5, 6],
    #[2, 192, 1, 3, 2, 5, 4, 7, 6, 0, 7, 0, 2, 1, 4, 3, 6, 5],
    #[3, 248, 3, 5, 0, 7, 2, 6, 4, 1, 2, 7, 4, 0, 6, 1, 5, 3],
    #[4, 192, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[5, 248, 3, 0, 5, 2, 7, 4, 6, 1, 1, 7, 3, 0, 5, 2, 6, 4],
    #[6, 211, 0, 4, 5, 2, 3, 7, 6, 1, 0, 7, 3, 4, 1, 2, 6, 5],
    #[7, 215, 0, 4, 5, 2, 3, 7, 6, 1, 0, 7, 3, 4, 1, 2, 6, 5],
    #[8, 375, 2, 3, 1, 7, 4, 5, 6, 0, 7, 2, 0, 1, 4, 5, 6, 3],
    #[12, 400, 0, 2, 4, 7, 3, 5, 6, 1, 0, 7, 1, 4, 2, 5, 6, 3],
    #[16, 375, 2, 1, 3, 4, 7, 6, 5, 0, 7, 1, 0, 2, 3, 6, 5, 4],
    #[18, 400, 0, 4, 2, 3, 7, 6, 5, 1, 0, 7, 2, 3, 1, 6, 5, 4],
    #[24, 357, 2, 0, 1, 6, 7, 4, 5, 3, 1, 2, 0, 7, 5, 6, 3, 4],
    #[32, 369, 1, 3, 2, 4, 5, 7, 6, 0, 7, 0, 2, 1, 3, 4, 6, 5],
    #[33, 358, 3, 2, 0, 4, 5, 7, 6, 1, 2, 7, 1, 0, 3, 4, 6, 5],
    #[36, 297, 0, 1, 4, 3, 5, 7, 6, 2, 0, 1, 7, 3, 2, 4, 6, 5],
    #[37, 399, 2, 0, 3, 1, 5, 7, 4, 6, 1, 3, 0, 2, 6, 4, 7, 5],
    #[40, 302, 1, 2, 0, 6, 4, 7, 5, 3, 2, 0, 1, 7, 4, 6, 3, 5],
    #[44, 353, 0, 1, 3, 6, 2, 7, 4, 5, 0, 1, 4, 2, 6, 7, 3, 5],
    #[64, 369, 1, 2, 3, 5, 4, 6, 7, 0, 7, 0, 1, 2, 4, 3, 5, 6],
    #[65, 358, 3, 0, 2, 5, 4, 6, 7, 1, 1, 7, 2, 0, 4, 3, 5, 6],
    #[66, 297, 0, 4, 1, 5, 3, 6, 7, 2, 0, 2, 7, 4, 1, 3, 5, 6],
    #[67, 399, 2, 3, 0, 5, 1, 4, 7, 6, 2, 4, 0, 1, 5, 3, 7, 6],
    #[80, 302, 1, 0, 2, 4, 6, 5, 7, 3, 1, 0, 2, 7, 3, 5, 4, 6],
    #[82, 353, 0, 3, 1, 2, 6, 4, 7, 5, 0, 2, 3, 1, 5, 7, 4, 6]]
  | 88 => #[
    #[0, 88, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[1, 274, 5, 3, 2, 1, 4, 7, 6, 0, 7, 3, 2, 1, 4, 0, 6, 5],
    #[2, 274, 3, 5, 1, 2, 4, 6, 7, 0, 7, 2, 3, 0, 4, 1, 5, 6],
    #[4, 274, 2, 1, 5, 3, 4, 7, 6, 0, 7, 1, 0, 3, 4, 2, 6, 5],
    #[5, 300, 5, 0, 6, 1, 2, 7, 4, 3, 1, 3, 4, 7, 6, 0, 2, 5],
    #[6, 301, 0, 4, 6, 3, 2, 5, 7, 1, 0, 7, 4, 3, 1, 5, 2, 6],
    #[8, 274, 1, 2, 3, 5, 4, 6, 7, 0, 7, 0, 1, 2, 4, 3, 5, 6],
    #[9, 301, 4, 0, 3, 6, 2, 7, 5, 1, 1, 7, 4, 2, 0, 6, 3, 5],
    #[10, 300, 0, 5, 1, 6, 2, 4, 7, 3, 0, 2, 4, 7, 5, 1, 3, 6],
    #[16, 272, 1, 2, 3, 4, 5, 6, 7, 0, 7, 0, 1, 2, 3, 4, 5, 6],
    #[17, 247, 5, 2, 1, 0, 7, 6, 4, 3, 3, 2, 1, 7, 6, 0, 5, 4],
    #[18, 247, 2, 5, 0, 1, 7, 4, 6, 3, 2, 3, 0, 7, 5, 1, 6, 4],
    #[20, 247, 1, 0, 5, 2, 7, 6, 4, 3, 1, 0, 3, 7, 6, 2, 5, 4],
    #[21, 207, 3, 0, 4, 1, 5, 6, 2, 7, 1, 3, 6, 0, 2, 4, 5, 7],
    #[22, 211, 0, 2, 5, 1, 7, 3, 4, 6, 0, 3, 1, 5, 6, 2, 7, 4],
    #[24, 247, 0, 1, 2, 5, 7, 4, 6, 3, 0, 1, 2, 7, 5, 3, 6, 4],
    #[25, 211, 2, 0, 1, 5, 7, 4, 3, 6, 1, 2, 0, 6, 5, 3, 7, 4],
    #[26, 207, 0, 3, 1, 4, 5, 2, 6, 7, 0, 2, 5, 1, 3, 4, 6, 7],
    #[32, 374, 3, 1, 4, 2, 5, 7, 6, 0, 7, 1, 3, 0, 2, 4, 6, 5],
    #[34, 289, 3, 6, 1, 0, 2, 7, 5, 4, 3, 2, 4, 0, 7, 6, 1, 5],
    #[40, 289, 1, 0, 3, 6, 2, 7, 5, 4, 1, 0, 4, 2, 7, 6, 3, 5],
    #[42, 400, 1, 4, 2, 5, 0, 7, 3, 6, 4, 0, 2, 6, 1, 3, 7, 5],
    #[64, 374, 1, 3, 2, 4, 5, 6, 7, 0, 7, 0, 2, 1, 3, 4, 5, 6],
    #[65, 289, 6, 3, 0, 1, 2, 5, 7, 4, 2, 3, 4, 1, 7, 5, 0, 6],
    #[68, 289, 0, 1, 6, 3, 2, 5, 7, 4, 0, 1, 4, 3, 7, 5, 2, 6],
    #[69, 400, 4, 1, 5, 2, 0, 3, 7, 6, 4, 1, 3, 5, 0, 2, 7, 6],
    #[96, 347, 0, 1, 2, 3, 4, 6, 7, 5, 0, 1, 2, 3, 4, 7, 5, 6]]
  | _ => #[]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_40 : selectedParentCheck 7 410 40 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 40) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_46 : selectedParentCheck 7 410 46 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 46) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_55 : selectedParentCheck 7 410 55 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 55) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_56 : selectedParentCheck 7 410 56 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 56) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_57 : selectedParentCheck 7 410 57 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 57) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_63 : selectedParentCheck 7 410 63 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 63) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_70 : selectedParentCheck 7 410 70 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 70) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_76 : selectedParentCheck 7 410 76 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 76) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selectedCheck7_88 : selectedParentCheck 7 410 88 atlasLevel7Rows atlasLevel8Rows (selectedEntries7 88) = true := by
  decide +kernel

private theorem selectedChecks7 (i : Nat) (hi : i ∈ residualAtlasGood7) :
    selectedParentCheck 7 410 i atlasLevel7Rows atlasLevel8Rows (selectedEntries7 i) = true := by
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selectedCheck7_40
  · exact selectedCheck7_46
  · exact selectedCheck7_55
  · exact selectedCheck7_56
  · exact selectedCheck7_57
  · exact selectedCheck7_63
  · exact selectedCheck7_70
  · exact selectedCheck7_76
  · exact selectedCheck7_88

private theorem selectedCoverage8 (G : SimpleGraph (Fin 8))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ Q, Q ∈ atlasGraphList (n := 8) (m := 410) atlasLevel8Rows ∧
      Nonempty (G ≃g Q) :=
  selectedAtlasExtension (N := 107) atlasLevel7Rows atlasLevel8Rows residualAtlasGood7 selectedEntries7 (by decide)
    residual_atlas_cover_7 selectedChecks7 G hTri hFree

theorem residual_atlas_cover_8 (G : SimpleGraph (Fin 8))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 410, i.val ∈ residualAtlasGood8 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel8Rows residualAtlasGood8 witnesses8
    atlas_witnesses_8 (selectedCoverage8 G hTri hFree) hFree

end Erdos151.Order67

end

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

private def minWeight (weight : Nat → Nat) : List Nat → Nat
  | [] => 256
  | m :: masks => min (weight m) (minWeight weight masks)

private theorem minWeight_le_of_mem (weight : Nat → Nat) {m : Nat} {masks : List Nat} (h : m ∈ masks) :
    minWeight weight masks ≤ weight m := by
  induction masks with
  | nil => simp at h
  | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hm)

private theorem sum_map_le_of_mem {α : Type*} (xs : List α) (left right : α → Nat)
    (h : ∀ x ∈ xs, left x ≤ right x) : (xs.map left).sum ≤ (xs.map right).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private def prune (pairOK : Nat → Nat → Nat → Nat → Bool) (i m : Nat)
    (rest : List (Nat × List Nat)) : List (Nat × List Nat) :=
  rest.map fun (j, domain) => (j, domain.filter fun other => pairOK i j m other)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cutSearch (pairOK : Nat → Nat → Nat → Nat → Bool) (weight : Nat → Nat) :
    Nat → Nat → List (Nat × List Nat) → Bool
  | 0, _, domains => domains.isEmpty
  | _ + 1, _, [] => true
  | fuel + 1, budget, domains@((i, domain) :: rest) =>
    decide ((domains.map fun row => minWeight weight row.2).sum ≤ budget) &&
      domain.any fun m =>
        decide (weight m ≤ budget) &&
          cutSearch pairOK weight fuel (budget - weight m) (prune pairOK i m rest)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cutSearch_complete (pairOK : Nat → Nat → Nat → Nat → Bool) (weight masks : Nat → Nat)
    (fuel budget : Nat) (domains : List (Nat × List Nat)) (hlen : domains.length ≤ fuel)
    (hDistinct : (domains.map Prod.fst).Nodup)
    (hDomain : ∀ row ∈ domains, masks row.1 ∈ row.2)
    (hPair : ∀ i ∈ domains.map Prod.fst, ∀ j ∈ domains.map Prod.fst, i ≠ j →
      pairOK i j (masks i) (masks j) = true)
    (hCost : ((domains.map fun row => weight (masks row.1)).sum) ≤ budget) :
    cutSearch pairOK weight fuel budget domains = true := by
  induction fuel generalizing budget domains with
  | zero =>
      have h : domains = [] := List.length_eq_zero_iff.mp (by omega)
      simp [h, cutSearch]
  | succ fuel ih =>
      cases domains with
      | nil => simp [cutSearch]
      | cons row rest =>
        obtain ⟨i, domain⟩ := row
        have hLower := sum_map_le_of_mem ((i, domain) :: rest)
          (fun row => minWeight weight row.2) (fun row => weight (masks row.1))
          (fun row hr => minWeight_le_of_mem _ (hDomain row hr))
        simp only [cutSearch, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        refine ⟨hLower.trans hCost, masks i, hDomain (i, domain) (by simp), ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at hCost
          omega
        let next := prune pairOK i (masks i) rest
        have hIndices : next.map Prod.fst = rest.map Prod.fst := by
          simp [next, prune, List.map_map, Function.comp_def]
        have hWeights : (next.map fun row => weight (masks row.1)) =
            (rest.map fun row => weight (masks row.1)) := by
          simp [next, prune, List.map_map, Function.comp_def]
        have hTail : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hDistinct).2
        have hi : i ∉ rest.map Prod.fst := (List.nodup_cons.mp hDistinct).1
        apply ih (budget - weight (masks i)) next
        · simp only [next, prune, List.length_map]
          simpa using hlen
        · rwa [hIndices]
        · intro row hr
          obtain ⟨⟨j, options⟩, hj, rfl⟩ := List.mem_map.mp hr
          have hj' : j ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(j, options), hj, rfl⟩
          have hij : i ≠ j := fun he => hi (he.symm ▸ hj')
          exact List.mem_filter.mpr ⟨hDomain (j, options) (by simp [hj]), hPair i (by simp)
            j (by simp [hj']) hij⟩
        · rw [hIndices]
          intro j hj k hk hne
          exact hPair j (by simp [hj]) k (by simp [hk]) hne
        · rw [hWeights]
          simp only [List.map_cons, List.sum_cons] at hCost
          omega

theorem residual_root_mask_card_le_size (s mask : Nat) : residualRootMaskCard s mask ≤ s := by
  simpa [residualRootMaskCard] using List.length_filter_le (p := mask.testBit) (List.range s)

theorem ResidualRootCutModel.min_width {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks) (i : Nat)
    (hi : i < d) :
    d - 1 - residualRootNeighborDegree d neighbors i ≤ residualRootMaskCard s (masks i) := by
  have h := model.rowsOK i hi
  simp only [residualRootRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private def sizedDomains (s d : Nat) (outside neighbors : Array Nat) (widths selected : List Nat) :
    List (Nat × List Nat) :=
  selected.map fun i => (i, (List.range (2^s)).filter fun m =>
    decide (residualRootMaskCard s m = widths[i]?.getD 0) && residualRootRowCheck s d outside neighbors i m)

def residualRootPackedLookup (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1

def ResidualRootPackedTablesValid (s : Nat) (outside : Array Nat) (common touching : Nat) : Prop :=
  ∀ i : Fin (2^s), residualRootPackedLookup common i.val = residualRootIntersectionCheck s outside i.val ∧
    residualRootPackedLookup touching i.val = residualRootUnionCheck s outside i.val

private def packedPair (neighbors : Array Nat) (common touching : Nat) (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootPackedLookup common (m &&& other)
  else residualRootPackedLookup touching (m ||| other)

private theorem packedPair_eq {s : Nat} {outside neighbors : Array Nat} {common touching i j m other : Nat}
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hm : m < 2^s) (ho : other < 2^s) :
    packedPair neighbors common touching i j m other = residualRootPairCheck s outside neighbors i j m other := by
  have hi := (hTables ⟨m &&& other, Nat.and_lt_two_pow m ho⟩).1
  have hu := (hTables ⟨m ||| other, Nat.or_lt_two_pow hm ho⟩).2
  change residualRootPackedLookup common (m &&& other) = residualRootIntersectionCheck s outside (m &&& other) at hi
  change residualRootPackedLookup touching (m ||| other) = residualRootUnionCheck s outside (m ||| other) at hu
  simp [packedPair, residualRootPairCheck, hi, hu]

private def sizedSearch (pairOK : Nat → Nat → Nat → Nat → Bool) :
    Nat → List (Nat × List Nat) → Bool
  | 0, domains => domains.isEmpty
  | _ + 1, [] => true
  | fuel + 1, (i, domain) :: rest =>
    domain.any fun m => sizedSearch pairOK fuel (prune pairOK i m rest)

private theorem sizedSearch_of_zero_cost (pairOK : Nat → Nat → Nat → Nat → Bool) (fuel : Nat)
    (domains : List (Nat × List Nat)) (h : cutSearch pairOK (fun _ => 0) fuel 0 domains = true) :
    sizedSearch pairOK fuel domains = true := by
  induction fuel generalizing domains with
  | zero => exact h
  | succ fuel ih =>
      cases domains with
      | nil => simp [sizedSearch]
      | cons row rest =>
        obtain ⟨i, domain⟩ := row
        simp only [cutSearch, Bool.and_eq_true, List.any_eq_true, le_refl, decide_true, Bool.true_and,
          Nat.sub_zero] at h
        obtain ⟨m, hm, hrec⟩ := h.2
        exact List.any_eq_true.mpr ⟨m, hm, ih _ hrec⟩

def residualRootSizedCutCandidate (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths selected : List Nat) : Bool :=
  sizedSearch (packedPair neighbors common touching) selected.length
    (sizedDomains s d outside neighbors widths selected)

theorem residual_root_sized_cut_model_searched {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (widths selected : List Nat) (hDistinct : selected.Nodup)
    (hRows : ∀ i ∈ selected, i < d ∧ residualRootMaskCard s (masks i) = widths[i]?.getD 0) :
    residualRootSizedCutCandidate s d outside neighbors common touching widths selected = true := by
  have hFirst : (sizedDomains s d outside neighbors widths selected).map Prod.fst = selected := by
    simp [sizedDomains, List.map_map, Function.comp_def]
  unfold residualRootSizedCutCandidate
  apply sizedSearch_of_zero_cost
  apply cutSearch_complete (masks := masks)
  · simp [sizedDomains]
  · simpa only [hFirst] using hDistinct
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hid, hWidth⟩ := hRows i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (model.maskBound i hid), ?_⟩
    simp [hWidth, model.rowsOK i hid]
  · rw [hFirst]
    intro i hi j hj hne
    have hid := (hRows i hi).1
    have hjd := (hRows j hj).1
    rw [packedPair_eq hTables (model.maskBound i hid) (model.maskBound j hjd)]
    exact model.pairsOK i j hid hjd hne
  · simp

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

theorem residual_root_width_cases_exclude {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hCuts : ∀ widths ∈ residualRootWidthCandidates s d neighbors budget,
      ∃ selected : List Nat, selected.Nodup ∧ (∀ i ∈ selected, i < d) ∧
        residualRootSizedCutCandidate s d outside neighbors common touching widths selected = false) : False := by
  let width (i : Nat) := residualRootMaskCard s (masks i)
  let widths := (List.range d).map width
  obtain ⟨selected, hDistinct, hIdx, hExcluded⟩ :=
    hCuts widths (residual_root_model_widths_mem model pairWidth)
  have hSearched := residual_root_sized_cut_model_searched model hTables widths selected hDistinct
    (fun i hi => ⟨hIdx i hi, (mapped_width_at width (hIdx i hi)).symm⟩)
  rw [hExcluded] at hSearched
  contradiction

def residualRootWidthCertificateCheck (s d : Nat) (outside neighbors : Array Nat) (budget : Nat)
    (common touching : Nat) (certificates : List (List Nat × List Nat)) : Bool :=
  (residualRootWidthCandidates s d neighbors budget).all fun widths =>
    certificates.any fun (witness, selected) =>
      decide (widths = witness) &&
        (decide selected.Nodup &&
          (selected.all (fun i => decide (i < d)) &&
            !residualRootSizedCutCandidate s d outside neighbors common touching widths selected))

theorem residual_root_width_certificate_excludes {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (pairWidth : ResidualRootPairWidthBound s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (certificates : List (List Nat × List Nat))
    (hChecked : residualRootWidthCertificateCheck s d outside neighbors budget common touching certificates = true) :
    False := by
  apply residual_root_width_cases_exclude model pairWidth hTables
  intro widths hw
  obtain ⟨⟨_, selected⟩, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hChecked widths hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨selected, h.2.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp h.2.2.1 i hi), ?_⟩
  have hFalse := h.2.2.2
  exact Bool.eq_false_iff.mpr fun hTrue => by simp [hTrue] at hFalse

end Erdos151.Order67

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

/- Order67ResidualRootCuts12S40 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S40_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S40_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S40_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S40_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S40_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S40_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon40 residualRootTouching40
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_40 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[40]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_40 _ ResidualRootCuts12S40_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S46 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S46_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S46_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S46_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S46_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S46_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S46_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon46 residualRootTouching46
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_46 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[46]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_46 _ ResidualRootCuts12S46_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S55 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S55_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S55_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S55_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S55_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S55_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S55_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon55 residualRootTouching55
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_55 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[55]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_55 _ ResidualRootCuts12S55_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S56 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S56_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S56_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([3, 2, 2, 1], [1, 2, 0])] = true := by
  decide +kernel

private theorem ResidualRootCuts12S56_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([2, 2, 2, 2], [0, 1, 2, 3])] = true := by
  decide +kernel

private theorem ResidualRootCuts12S56_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S56_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S56_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([2, 2, 2, 0], [0, 1, 2]),
      ([2, 2, 2, 1], [0, 1, 2]),
      ([2, 2, 3, 0], [0, 1, 2]),
      ([2, 3, 2, 0], [0, 2, 1]),
      ([3, 2, 2, 0], [1, 2, 0])] = true := by
  decide +kernel

theorem residual_root_cuts_12_56 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ ResidualRootCuts12S56_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S57 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S57_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S57_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S57_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S57_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S57_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S57_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon57 residualRootTouching57
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_57 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_57 _ ResidualRootCuts12S57_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S63 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S63_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S63_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S63_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S63_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S63_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S63_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon63 residualRootTouching63
      [([2, 2, 2, 0], [0, 1, 2])] = true := by
  decide +kernel

theorem residual_root_cuts_12_63 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_63 _ ResidualRootCuts12S63_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S70 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S70_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S70_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S70_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S70_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S70_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S70_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon70 residualRootTouching70
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_70 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_70 _ ResidualRootCuts12S70_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S76 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S76_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S76_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S76_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S76_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S76_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S76_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon76 residualRootTouching76
      [([2, 2, 2, 0], [0, 1, 2])] = true := by
  decide +kernel

theorem residual_root_cuts_12_76 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_76 _ ResidualRootCuts12S76_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts12S88 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts12S88_cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S88_cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S88_cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S88_cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S88_cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts12S88_cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon88 residualRootTouching88
      [] = true := by
  decide +kernel

theorem residual_root_cuts_12_88 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_88 _ ResidualRootCuts12S88_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts13S211 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts13S211_cut1 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 2, 2], [2, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts13S211_cut2 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S211_cut3 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S211_cut4 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S211_cut5 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S211_cut6 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 32)
      residualRootCommon211 residualRootTouching211
      [([2, 3, 3, 0], [0, 1, 2]),
      ([3, 2, 3, 0], [1, 0, 2]),
      ([3, 3, 2, 0], [2, 0, 1])] = true := by
  decide +kernel

theorem residual_root_cuts_13_211 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts13S211_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts13S215 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts13S215_cut1 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 2, 2], [2, 0, 1]),
      ([3, 3, 2, 3], [2, 0, 1]),
      ([3, 3, 3, 2], [0, 1, 2]),
      ([3, 4, 2, 2], [2, 1, 0]),
      ([4, 3, 2, 2], [2, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts13S215_cut2 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([3, 2, 3, 2], [1, 0, 2]),
      ([3, 3, 2, 2], [2, 0, 1]),
      ([4, 2, 3, 1], [1, 0, 2]),
      ([4, 3, 2, 1], [2, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts13S215_cut3 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([2, 2, 3, 3], [0, 1, 2, 3]),
      ([3, 3, 2, 2], [2, 3, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts13S215_cut4 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S215_cut5 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S215_cut6 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([2, 3, 3, 0], [0, 1, 2]),
      ([2, 3, 3, 1], [0, 1, 2]),
      ([2, 3, 4, 0], [0, 2, 1]),
      ([2, 4, 3, 0], [0, 1, 2]),
      ([3, 2, 3, 0], [1, 0, 2]),
      ([3, 2, 3, 1], [1, 0, 2]),
      ([3, 2, 4, 0], [1, 2, 0]),
      ([3, 3, 2, 0], [2, 0, 1]),
      ([3, 3, 2, 1], [2, 0, 1]),
      ([3, 3, 3, 0], [0, 1, 2]),
      ([3, 4, 2, 0], [2, 1, 0]),
      ([4, 2, 3, 0], [1, 0, 2]),
      ([4, 3, 2, 0], [2, 0, 1])] = true := by
  decide +kernel

theorem residual_root_cuts_13_215 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts13S215_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts13S243 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts13S243_cut1 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S243_cut2 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S243_cut3 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S243_cut4 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S243_cut5 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts13S243_cut6 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 32)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

theorem residual_root_cuts_13_243 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts13S243_cut6

end Erdos151.Order67

end

/- Order67ResidualRootCuts14S211 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts14S211_cut3 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[3]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut4 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[4]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut5 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[5]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut7 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[7]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[7]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut8 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[8]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[8]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut9 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[9]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut10 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[10]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[10]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut11 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[11]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[11]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S211_cut13 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel5Rows[13]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[13]?.getD #[]) 38)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

theorem residual_root_cuts_14_211 (i : Fin 14) (hi : i.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut7
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut8
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut10
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut11
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts14S211_cut13

end Erdos151.Order67

end

/- Order67ResidualRootCuts14S215 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts14S215_cut3 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[3]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut4 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[4]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 2, 2], [4, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut5 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[5]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut7 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[7]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[7]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2], [0, 2, 3])] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut8 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[8]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[8]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 2, 3, 2], [4, 0, 1]),
      ([3, 3, 3, 2, 2], [4, 0, 1])] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut9 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[9]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut10 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[10]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[10]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 2, 2], [0, 1, 2]),
      ([4, 3, 3, 2, 1], [3, 1, 2])] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut11 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[11]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[11]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S215_cut13 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[13]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[13]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

theorem residual_root_cuts_14_215 (i : Fin 14) (hi : i.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut7
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut8
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut10
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut11
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts14S215_cut13

end Erdos151.Order67

end

/- Order67ResidualRootCuts14S243 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts14S243_cut3 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[3]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut4 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[4]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut5 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[5]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut7 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[7]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[7]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut8 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[8]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[8]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut9 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[9]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut10 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[10]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[10]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut11 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[11]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[11]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts14S243_cut13 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel5Rows[13]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[13]?.getD #[]) 38)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

theorem residual_root_cuts_14_243 (i : Fin 14) (hi : i.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut7
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut8
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut10
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut11
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts14S243_cut13

end Erdos151.Order67

end

/- Order67ResidualRootCuts15S211 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts15S211_cut9 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut14 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[14]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut15 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[15]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut16 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[16]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut18 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[18]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut19 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[19]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut20 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[20]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut21 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[21]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut23 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[23]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut24 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[24]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut25 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[25]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut28 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[28]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut31 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[31]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 3, 3, 2, 2], [5, 0, 2])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut32 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[32]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S211_cut33 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[33]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]) 46)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

theorem residual_root_cuts_15_211 (i : Fin 38) (hi : i.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[]) 46) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut14
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut15
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut16
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut18
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut19
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut20
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut21
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut23
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut24
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut25
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut28
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut31
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut32
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ ResidualRootCuts15S211_cut33

end Erdos151.Order67

end

/- Order67ResidualRootCuts15S215 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts15S215_cut9 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut14 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[14]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut15 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[15]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut16 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[16]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut18 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[18]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 3, 3, 2], [5, 0, 2])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut19 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[19]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut20 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[20]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 3, 3], [0, 3, 4])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut21 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[21]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut23 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[23]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 2, 2, 3], [4, 0, 5]),
      ([4, 3, 3, 2, 3, 2], [5, 0, 4])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut24 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[24]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 2, 3, 2, 3], [4, 0, 5]),
      ([3, 3, 2, 3, 3, 2], [5, 0, 4]),
      ([3, 3, 3, 2, 2, 3], [4, 0, 5]),
      ([3, 3, 3, 2, 3, 2], [5, 0, 4])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut25 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[25]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut28 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[28]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([4, 4, 3, 3, 2, 2], [5, 0, 2])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut31 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[31]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2, 2], [5, 0, 2]),
      ([3, 3, 3, 3, 2, 3], [0, 2, 5]),
      ([3, 3, 3, 3, 3, 2], [5, 0, 2]),
      ([3, 3, 3, 4, 2, 2], [5, 0, 2]),
      ([3, 3, 4, 3, 2, 2], [5, 2, 0]),
      ([3, 4, 3, 3, 2, 2], [5, 0, 2]),
      ([4, 3, 3, 3, 2, 2], [5, 0, 2])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut32 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[32]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2, 3], [0, 2, 3]),
      ([3, 3, 3, 3, 3, 2], [0, 2, 3])] = true := by
  decide +kernel

private theorem ResidualRootCuts15S215_cut33 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[33]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]) 46)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 3, 3, 2], [5, 0, 1, 2])] = true := by
  decide +kernel

theorem residual_root_cuts_15_215 (i : Fin 38) (hi : i.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[]) 46) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut14
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut15
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut16
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut18
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut19
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut20
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut21
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut23
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut24
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut25
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut28
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut31
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut32
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ ResidualRootCuts15S215_cut33

end Erdos151.Order67

end

/- Order67ResidualRootCuts15S243 -/

section

namespace Erdos151.Order67

private theorem ResidualRootCuts15S243_cut9 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut14 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[14]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut15 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[15]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut16 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[16]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut18 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[18]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut19 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[19]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut20 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[20]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut21 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[21]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut23 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[23]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut24 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[24]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut25 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[25]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut28 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[28]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut31 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[31]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut32 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[32]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

private theorem ResidualRootCuts15S243_cut33 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel6Rows[33]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]) 46)
      residualRootCommon243 residualRootTouching243
      [] = true := by
  decide +kernel

theorem residual_root_cuts_15_243 (i : Fin 38) (hi : i.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[243]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[]) 46) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut14
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut15
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut16
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut18
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut19
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut20
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut21
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut23
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut24
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut25
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut28
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut31
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut32
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_243 _ ResidualRootCuts15S243_cut33

end Erdos151.Order67

end

/- Order67ResidualRootCutCoverage -/

section

namespace Erdos151.Order67

theorem residual_root_cut_coverage_12 (iS : Fin 107) (iN : Fin 7)
    (hS : iS.val ∈ residualAtlasGood7) (hN : iN.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_12_40 iN hN model pairWidth
  · exact residual_root_cuts_12_46 iN hN model pairWidth
  · exact residual_root_cuts_12_55 iN hN model pairWidth
  · exact residual_root_cuts_12_56 iN hN model pairWidth
  · exact residual_root_cuts_12_57 iN hN model pairWidth
  · exact residual_root_cuts_12_63 iN hN model pairWidth
  · exact residual_root_cuts_12_70 iN hN model pairWidth
  · exact residual_root_cuts_12_76 iN hN model pairWidth
  · exact residual_root_cuts_12_88 iN hN model pairWidth

theorem residual_root_cut_coverage_13 (iS : Fin 410) (iN : Fin 7)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel4Rows[iN.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_13_211 iN hN model pairWidth
  · exact residual_root_cuts_13_215 iN hN model pairWidth
  · exact residual_root_cuts_13_243 iN hN model pairWidth

theorem residual_root_cut_coverage_14 (iS : Fin 410) (iN : Fin 14)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel5Rows[iN.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_14_211 iN hN model pairWidth
  · exact residual_root_cuts_14_215 iN hN model pairWidth
  · exact residual_root_cuts_14_243 iN hN model pairWidth

theorem residual_root_cut_coverage_15 (iS : Fin 410) (iN : Fin 38)
    (hS : iS.val ∈ residualAtlasGood8) (hN : iN.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel6Rows[iN.val]?.getD #[]) 46) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[iN.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model
  · exact residual_root_cuts_15_211 iN hN model pairWidth
  · exact residual_root_cuts_15_215 iN hN model pairWidth
  · exact residual_root_cuts_15_243 iN hN model pairWidth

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

theorem residual_neighbor_triple_triangle_free {n : Nat}
    {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4) {v x y z : Fin n}
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z) :
    ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := by
  rintro ⟨hxy, hxz, hyz⟩
  have ht : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  apply hG _ (ht.insert (a := v) ?_)
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

open Classical in
theorem residual_eight_nonneighbor_internal_degree {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x : Fin 12}
    (hS : (Gᶜ.neighborFinset v).card = 8) (hx : x ∈ Gᶜ.neighborFinset v) :
    4 ≤ (G.neighborFinset x ∩ Gᶜ.neighborFinset v).card := by
  let S := Gᶜ.neighborFinset v
  let A := G.neighborFinset x ∩ S
  let B := Gᶜ.neighborFinset x ∩ S
  have hB : B.card ≤ 3 := by
    have hcl : G.IsClique (B : Set (Fin 12)) := by
      intro a ha b hb habNe
      obtain ⟨hxa, hav⟩ := mem_inter.mp ha
      obtain ⟨hxb, hbv⟩ := mem_inter.mp hb
      by_contra hnon
      have ht : Gᶜ.IsNClique 3 ({x, a, b} : Finset (Fin 12)) :=
        is3Clique_iff.mpr ⟨x, a, b, (Gᶜ.mem_neighborFinset _ _).mp hxa,
          (Gᶜ.mem_neighborFinset _ _).mp hxb, (G.compl_adj _ _).mpr ⟨habNe, hnon⟩, rfl⟩
      apply hGc _ (ht.insert (a := v) ?_)
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (Gᶜ.mem_neighborFinset _ _).mp hx
      · exact (Gᶜ.mem_neighborFinset _ _).mp hav
      · exact (Gᶜ.mem_neighborFinset _ _).mp hbv
    by_contra! h
    obtain ⟨T, hTB, hTcard⟩ := exists_subset_card_eq (show 4 ≤ B.card by omega)
    have hfree : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
    exact hfree (Set.subset_univ _) ⟨hcl.subset hTB, hTcard⟩
  have hc : S ⊆ insert x (A ∪ B) := by
    intro y hy
    by_cases heq : y = x
    · subst y
      exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases hadj : G.Adj x y
    · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hy⟩)
    · exact mem_union_right _ (mem_inter.mpr
        ⟨(Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hy⟩)
  have h := (card_mono hc).trans (card_insert_le x (A ∪ B))
  have hun := card_union_le A B
  change S.card = 8 at hS
  change 4 ≤ A.card
  omega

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

open Classical in
theorem residual_nonadjacent_pair_crossing {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) (S : Finset (Fin n))
    (hx : x ∉ S) (hy : y ∉ S) (hS : S.card = 8) :
    5 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card := by
  have h := residual_nonadjacent_pair_crossing_general hG hGc hxy hxy' S hx hy
  omega

open Classical in
theorem residual_independent_triple_crossing {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hGc : Gᶜ.CliqueFree 4)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : ¬ G.Adj x y) (hxz' : ¬ G.Adj x z) (hyz' : ¬ G.Adj y z)
    (S : Finset (Fin n)) (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S) :
    S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card := by
  have hcover : S ⊆ (S.filter (G.Adj x) ∪ S.filter (G.Adj y)) ∪ S.filter (G.Adj z) := by
    intro w hw
    by_cases h1 : G.Adj x w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩))
    by_cases h2 : G.Adj y w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩))
    by_cases h3 : G.Adj z w
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, h3⟩)
    have ht : Gᶜ.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨x, y, z, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
        (G.compl_adj _ _).mpr ⟨hxz, hxz'⟩,
        (G.compl_adj _ _).mpr ⟨hyz, hyz'⟩, rfl⟩
    exfalso
    apply hGc _ (ht.insert (a := w) ?_)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (G.compl_adj _ _).mpr ⟨fun e => hx (e ▸ hw), fun h => h1 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨fun e => hy (e ▸ hw), fun h => h2 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨fun e => hz (e ▸ hw), fun h => h3 h.symm⟩
  have h1 := card_mono hcover
  have h2 := card_union_le (S.filter (G.Adj x) ∪ S.filter (G.Adj y)) (S.filter (G.Adj z))
  have h3 := card_union_le (S.filter (G.Adj x)) (S.filter (G.Adj y))
  omega

open Classical in
theorem residual_three_neighbor_degree_bound {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    {v x y z : Fin n} (hyz : y ≠ z) (S : Finset (Fin n))
    (hcover : ∀ w, w ∉ S → w = v ∨ w = x ∨ w = y ∨ w = z) :
    G.degree x ≤ 1 + (S.filter (G.Adj x)).card +
      (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) := by
  let A := S.filter (G.Adj x)
  let B := ({y, z} : Finset (Fin n)).filter (G.Adj x)
  have hsub : G.neighborFinset x ⊆ insert v (A ∪ B) := by
    intro w hw
    have hwx := (G.mem_neighborFinset _ _).mp hw
    by_cases hwS : w ∈ S
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hwS, hwx⟩))
    rcases hcover w hwS with rfl | rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact False.elim (G.irrefl hwx)
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨by simp, hwx⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨by simp, hwx⟩))
  have h1 := card_mono hsub
  have h2 := card_insert_le v (A ∪ B)
  have h3 := card_union_le A B
  have hB : B.card = (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) := by
    by_cases hxy : G.Adj x y <;> by_cases hxz : G.Adj x z <;>
      simp [B, filter_insert, filter_singleton, hyz, hxy, hxz]
  rw [G.card_neighborFinset_eq_degree] at h1
  change G.degree x ≤ 1 + A.card + _ + _
  omega

theorem residual_twelve_three_neighbor_cut
    (a b c : Nat) (ab ac bc : Bool)
    (hTriangle : ¬ (ab = true ∧ ac = true ∧ bc = true))
    (ha : 2 ≤ a + (if ab then 1 else 0) + (if ac then 1 else 0))
    (hb : 2 ≤ b + (if ab then 1 else 0) + (if bc then 1 else 0))
    (hc : 2 ≤ c + (if ac then 1 else 0) + (if bc then 1 else 0))
    (hab : ab = false → 5 ≤ a + b)
    (hac : ac = false → 5 ≤ a + c)
    (hbc : bc = false → 5 ≤ b + c)
    (hEmpty : ab = false → ac = false → bc = false → 8 ≤ a + b + c) :
    7 ≤ a + b + c + (if ab then 1 else 0) +
      (if ac then 1 else 0) + (if bc then 1 else 0) := by
  cases ab <;> cases ac <;> cases bc <;> simp_all <;> omega

open Classical in
theorem residual_twelve_three_graph_cut {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htri : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (S : Finset (Fin n)) (hS : S.card = 8)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (ha : 2 ≤ (S.filter (G.Adj x)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0))
    (hb : 2 ≤ (S.filter (G.Adj y)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj y z then 1 else 0))
    (hc : 2 ≤ (S.filter (G.Adj z)).card + (if G.Adj x z then 1 else 0) +
      (if G.Adj y z then 1 else 0)) :
    7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  have hcut : 7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if decide (G.Adj x y) then 1 else 0) +
      (if decide (G.Adj x z) then 1 else 0) + (if decide (G.Adj y z) then 1 else 0) := by
   apply residual_twelve_three_neighbor_cut _ _ _ (decide (G.Adj x y))
    (decide (G.Adj x z)) (decide (G.Adj y z))
   · simpa using htri
   · simpa using ha
   · simpa using hb
   · simpa using hc
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hxy (by simpa using h) S hx hy hS
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hxz (by simpa using h) S hx hz hS
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hyz (by simpa using h) S hy hz hS
   · intro h1 h2 h3
     have h := residual_independent_triple_crossing hGc hxy hxz hyz
       (by simpa using h1) (by simpa using h2) (by simpa using h3) S hx hy hz
     omega
  simpa using hcut

open Classical in
theorem residual_twelve_degree_three_root_cut {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x y z : Fin 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : G.neighborFinset v = {x, y, z})
    (hminx : 3 ≤ G.degree x) (hminy : 3 ≤ G.degree y) (hminz : 3 ≤ G.degree z) :
    let S := Gᶜ.neighborFinset v
    7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  let S := Gᶜ.neighborFinset v
  have hadj : G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := by
    have h : x ∈ G.neighborFinset v ∧ y ∈ G.neighborFinset v ∧ z ∈ G.neighborFinset v := by
      rw [hN]
      simp
    simpa using h
  have hvdeg : G.degree v = 3 := by
    rw [← G.card_neighborFinset_eq_degree, hN]
    simp [hxy, hxz, hyz]
  have hS : S.card = 8 := by simp [S, G.degree_compl, hvdeg]
  have hout {w} (hw : G.Adj v w) : w ∉ S := by
    intro h
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hw
  have hcover : ∀ w, w ∉ S → w = v ∨ w = x ∨ w = y ∨ w = z := by
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    have had : G.Adj v w := by
      by_contra hn
      apply hw
      exact (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm h, hn⟩)
    have hm := (G.mem_neighborFinset _ _).mpr had
    rw [hN] at hm
    simp only [mem_insert, mem_singleton] at hm
    exact Or.inr hm
  have ha := residual_three_neighbor_degree_bound (G := G) hyz S hcover
  have hb := residual_three_neighbor_degree_bound (G := G) (v := v) (x := y) hxz S (by
    intro w hw
    have h := hcover w hw
    tauto)
  have hc := residual_three_neighbor_degree_bound (G := G) (v := v) (x := z) hxy S (by
    intro w hw
    have h := hcover w hw
    tauto)
  apply residual_twelve_three_graph_cut hG hGc hxy hxz hyz
    (residual_neighbor_triple_triangle_free hG hadj.1 hadj.2.1 hadj.2.2)
    S hS (hout hadj.1) (hout hadj.2.1) (hout hadj.2.2)
  · omega
  · simp only [G.adj_comm y x] at hb
    omega
  · simp only [G.adj_comm z x, G.adj_comm z y] at hc
    omega

private theorem residual_cross_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborFinset x ∩ T).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ S).card := by
  have hcard (v : Fin n) (U : Finset (Fin n)) :
      (G.neighborFinset v ∩ U).card = ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    have hset : G.neighborFinset v ∩ U = U.filter (G.Adj v) := by
      ext u
      simp [and_comm]
    rw [hset, card_eq_sum_ones, sum_filter]
  simp_rw [hcard]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp only [G.adj_comm y x]))

open Classical in
theorem residual_twelve_degree_three_edges {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x y z : Fin 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : G.neighborFinset v = {x, y, z})
    (hminx : 3 ≤ G.degree x) (hminy : 3 ≤ G.degree y) (hminz : 3 ≤ G.degree z) :
    26 ≤ G.edgeFinset.card := by
  let S := Gᶜ.neighborFinset v
  have hadj : G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := by
    have h : x ∈ G.neighborFinset v ∧ y ∈ G.neighborFinset v ∧ z ∈ G.neighborFinset v := by
      rw [hN]
      simp
    simpa using h
  have hvx := hadj.1.ne
  have hvy := hadj.2.1.ne
  have hvz := hadj.2.2.ne
  have hvdeg : G.degree v = 3 := by
    rw [← G.card_neighborFinset_eq_degree, hN]
    simp [hxy, hxz, hyz]
  have hS : S.card = 8 := by simp [S, G.degree_compl, hvdeg]
  have hT : Sᶜ = ({v, x, y, z} : Finset (Fin 12)) := by
    ext w
    by_cases hw : w = v
    · subst w
      simp [S]
    · have hmem : w ∈ Sᶜ ↔ G.Adj v w := by
        simp only [mem_compl, S, Gᶜ.mem_neighborFinset, G.compl_adj]
        simp [Ne.symm hw]
      rw [hmem, ← G.mem_neighborFinset, hN]
      simp [hw]
  let dS (w : Fin 12) := (G.neighborFinset w ∩ S).card
  let dT (w : Fin 12) := (G.neighborFinset w ∩ Sᶜ).card
  have hpart (w) : dS w + dT w = G.degree w := by
    have h := card_inter_add_card_sdiff (G.neighborFinset w) S
    have heq : G.neighborFinset w \ S = G.neighborFinset w ∩ Sᶜ := by ext; simp
    simpa only [dS, dT, heq, G.card_neighborFinset_eq_degree] using h
  have hInternal : 32 ≤ ∑ w ∈ S, dS w := by
    have hcount : (∑ _ ∈ S, (4 : ℕ)) ≤ ∑ w ∈ S, dS w :=
      sum_le_sum (fun w hw => residual_eight_nonneighbor_internal_degree hG hGc hS hw)
    rw [sum_const, hS] at hcount
    simpa using hcount
  have hCross := residual_cross_degree_sum (G := G) S Sᶜ
  change (∑ w ∈ S, dT w) = ∑ w ∈ Sᶜ, dS w at hCross
  have hCut := residual_twelve_degree_three_root_cut hG hGc hxy hxz hyz hN hminx hminy hminz
  have hCutSum : 14 ≤ 2 * (∑ w ∈ Sᶜ, dS w) + (∑ w ∈ Sᶜ, dT w) - 6 := by
    have hds (w) : dS w = (S.filter (G.Adj w)).card := by
      apply congrArg Finset.card
      ext t
      simp [and_comm]
    have hdt (w) : dT w = (({v, x, y, z} : Finset (Fin 12)).filter (G.Adj w)).card := by
      apply congrArg Finset.card
      ext t
      simp [hT, and_comm]
    have hdsv : dS v = 0 := by
      rw [hds]
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro w hw hwadj
      exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hw)).2 hwadj
    rw [hT]
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, hvx, hvy, hvz,
      hxy, hxz, hyz, or_self, not_false_eq_true]
    simp only [hdsv, hds, hdt] at *
    change 7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) at hCut
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
      simp only [h1, h2, h3, if_true, if_false] at hCut <;>
      simp [filter_insert, filter_singleton, G.adj_comm, hadj.1, hadj.2.1, hadj.2.2,
        hvx, hvy, hvz, hxy, hxz, hyz, h1, h2, h3] <;> omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl S (fun w => G.degree w)] at hsum
  simp_rw [← hpart, sum_add_distrib] at hsum
  rw [hCross] at hsum
  omega

open Classical in
theorem residual_twelve_min_degree {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 12) : 3 ≤ G.degree v := by
  have h : (Gᶜ.neighborFinset v).card ≤ 8 := by
    apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
    intro T hT hclique
    apply hGc _ (hclique.insert (a := v) ?_)
    intro w hw
    exact (Gᶜ.mem_neighborFinset _ _).mp (hT hw)
  rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin] at h
  omega

open Classical in
theorem residual_twelve_edges_of_degree_three {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v : Fin 12}
    (hv : G.degree v = 3) : 26 ≤ G.edgeFinset.card := by
  have hcard : (G.neighborFinset v).card = 3 := by simpa using hv
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := card_eq_three.mp hcard
  exact residual_twelve_degree_three_edges hG hGc hxy hxz hyz hN
    (residual_twelve_min_degree hG hGc x) (residual_twelve_min_degree hG hGc y)
    (residual_twelve_min_degree hG hGc z)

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

/- Order67ResidualRootDensity -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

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

private abbrev SideAtlas (size count : Nat) (rows : Array (Array Nat)) (good : List Nat) : Prop :=
  ∀ B : SimpleGraph (Fin size), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
    ∃ i : Fin count, i.val ∈ good ∧
      Nonempty (B ≃g atlasGraphOfRows (n := size) (rows[i.val]?.getD #[]))

private abbrev RootCutCoverage (s d countS countN limit : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN → ∀ {masks : Nat → Nat},
    let outside := rowsS[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    ResidualRootCutModel s d outside neighbors (residualRootEdgeBudget s d outside neighbors limit) masks →
      ResidualRootPairWidthBound s d neighbors masks → False

private theorem residual_root_edge_limit_false {n s d countS countN limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) (hv : G.degree v = d) (hn : n = s + d + 1)
    (hMin : ∀ x, d ≤ G.degree x) (hLimit : G.edgeFinset.card ≤ limit)
    {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat}
    (hCoverS : SideAtlas s countS rowsS goodS) (hCoverN : SideAtlas d countN rowsN goodN)
    (hCuts : RootCutCoverage s d countS countN limit rowsS rowsN goodS goodN) : False := by
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hS, hN⟩ :=
    residual_root_atlas_labels hG hGc v hv hn rowsS rowsN goodS goodN hCoverS hCoverN
  obtain ⟨model, pairWidth⟩ := residual_root_physical_model_and_width hG hGc v
    (rowsS[iS.val]?.getD #[]) (rowsN[iN.val]?.getD #[]) (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hS hN hMin hLimit
  exact hCuts iS iN hGoodS hGoodN model pairWidth

theorem residual_root_eight_side_limit_false {n d countN limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hn : n = d + 9) (hLimit : G.edgeFinset.card ≤ limit) (hSmall : 2 * limit < n * (n - 9 + 1))
    {rowsN : Array (Array Nat)} {goodN : List Nat} (hCoverN : SideAtlas d countN rowsN goodN)
    (hCuts : RootCutCoverage 8 d 410 countN limit atlasLevel8Rows rowsN residualAtlasGood8 goodN) :
    False := by
  have hSparse : 2 * G.edgeFinset.card < n * (n - 9 + 1) := by omega
  obtain ⟨v, hv⟩ := residual_sparse_attains_min_degree hG hGc hSparse
  have hMin (x : Fin n) : d ≤ G.degree x := by
    have h := residual_degree_at_least_order_sub_nine hG hGc x
    omega
  exact residual_root_edge_limit_false hG hGc v (by omega) (by omega) hMin hLimit
    residual_atlas_cover_8 hCoverN hCuts

theorem residual_twelve_edges_ge_26 {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 26 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hMin (v : Fin 12) : 4 ≤ G.degree v := by
    by_contra! hLess
    have h := residual_degree_at_least_order_sub_nine hG hGc v
    have hThree : G.degree v = 3 := by omega
    have hEdges := residual_twelve_edges_of_degree_three hG hGc hThree
    omega
  have hExists : ∃ v, G.degree v = 4 := by
    by_contra! hMissing
    have hFive (v : Fin 12) : 5 ≤ G.degree v := by
      have h := hMin v
      have hn := hMissing v
      omega
    have hSum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun v _ => hFive v)
    simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
    rw [G.sum_degrees_eq_twice_card_edges] at hSum
    omega
  obtain ⟨v, hv⟩ := hExists
  exact residual_root_edge_limit_false hG hGc v hv (by decide) hMin (by omega)
    residual_atlas_cover_7 residual_atlas_cover_4 residual_root_cut_coverage_12

theorem residual_thirteen_edges_ge_33 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 33 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_4 residual_root_cut_coverage_13

theorem residual_fourteen_edges_ge_39 {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 39 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_5 residual_root_cut_coverage_14

theorem residual_fifteen_edges_ge_47 {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 47 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_6 residual_root_cut_coverage_15

end Erdos151.Order67

end

/- Order67TenAnchorVerifiedFloor -/

section

namespace Erdos151.Order67

open Finset SimpleGraph

theorem ten_anchor_mid_density_verified : TenAnchorMidDensity := by
  intro n hMin hMax G _ hG hGc
  interval_cases n
  · exact residual_twelve_edges_ge_26 hG hGc
  · exact residual_thirteen_edges_ge_33 hG hGc
  · exact residual_fourteen_edges_ge_39 hG hGc
  · exact residual_fifteen_edges_ge_47 hG hGc

end Erdos151.Order67

end

open Finset SimpleGraph Erdos151.Order67

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hMin hMax B inst hClique hComplement
  interval_cases n
  · exact residual_twelve_edges_ge_26 hClique hComplement
  · exact residual_thirteen_edges_ge_33 hClique hComplement
  · exact residual_fourteen_edges_ge_39 hClique hComplement
  · exact residual_fifteen_edges_ge_47 hClique hComplement

