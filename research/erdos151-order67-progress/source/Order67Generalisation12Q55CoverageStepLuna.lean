import Mathlib

/-! One-step coverage fact behind the maximal triangle-free link generator: any edge added when
completing the graph after deleting a root must lie inside the old root-neighborhood. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph

/-- Every finite triangle-free graph has a maximal triangle-free supergraph on the same vertex
set. This is the completion existence needed by the deletion-and-reinsertion coverage argument. -/
theorem exists_maximal_triangle_free_extension
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ F : SimpleGraph V, G ≤ F ∧ F.CliqueFree 3 ∧
      ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → F ≤ K → K ≤ F := by
  classical
  let P : Set (SimpleGraph V) := {K | G ≤ K ∧ K.CliqueFree 3}
  have hPne : P.Nonempty := ⟨G, le_rfl, hG⟩
  obtain ⟨F, hF, hMax⟩ := P.toFinite.exists_maximal hPne
  rcases hF with ⟨hGF, hFtri⟩
  refine ⟨F, hGF, hFtri, ?_⟩
  intro K hGK hKtri hFK
  exact hMax ⟨hGK, hKtri⟩ hFK

/-- Triangle-freeness stated as the absence of a three-cycle, so the recursive coverage
argument can use it without converting between clique embeddings and labelled triples. -/
def TriangleFreeRows {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

/-- A finite graph has a maximal triangle-free supergraph, with maximality phrased directly in
terms of edges and three-cycles. -/
theorem exists_maximal_triangle_free_rows_extension
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : TriangleFreeRows G) :
    ∃ F : SimpleGraph V, G ≤ F ∧ TriangleFreeRows F ∧
      ∀ K : SimpleGraph V, G ≤ K → TriangleFreeRows K → F ≤ K → K ≤ F := by
  classical
  let P : Set (SimpleGraph V) := {K | G ≤ K ∧ TriangleFreeRows K}
  have hPne : P.Nonempty := ⟨G, le_rfl, hG⟩
  obtain ⟨F, hF, hMax⟩ := P.toFinite.exists_maximal hPne
  rcases hF with ⟨hGF, hFtri⟩
  refine ⟨F, hGF, hFtri, ?_⟩
  intro K hGK hKtri hFK
  exact hMax ⟨hGK, hKtri⟩ hFK

/-- A triangle-free supergraph of the graph obtained by deleting v can add an old edge only
between two old neighbors of v. This is the graph-theoretic coverage step used when recovering
a maximal triangle-free graph by deleting v, completing, then reinserting v and deleting the
completion edges inside its link. -/
theorem added_completion_edge_inside_root_link
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (R : Finset V)
    (hRootOutside : v ∉ R)
    (hAllOtherInR : ∀ z, z ≠ v → z ∈ R)
    (F : SimpleGraph {x // x ∈ R}) [DecidableRel F.Adj]
    (hContains : ∀ x y, G.Adj x.1 y.1 → F.Adj x y)
    (hFTriangleFree : ∀ x y z, ¬ (F.Adj x y ∧ F.Adj y z ∧ F.Adj z x))
    (hGMaximal : ∀ x y, x ≠ y → ¬ G.Adj x y →
      ∃ z, G.Adj x z ∧ G.Adj z y)
    {x y : {x // x ∈ R}} (hxy : F.Adj x y)
    (hxyMissing : ¬ G.Adj x.1 y.1) :
    G.Adj v x.1 ∧ G.Adj v y.1 := by
  have hne : x.1 ≠ y.1 := by
    intro heq
    have hEq : x = y := Subtype.ext heq
    subst y
    exact F.irrefl hxy
  obtain ⟨z, hxz, hzy⟩ := hGMaximal x.1 y.1 hne hxyMissing
  by_cases hzv : z = v
  · subst z
    exact ⟨hxz.symm, hzy⟩
  · have hzR : z ∈ R := hAllOtherInR z hzv
    let z' : {x // x ∈ R} := ⟨z, hzR⟩
    have hxzF : F.Adj x z' := hContains x z' hxz
    have hzyF : F.Adj z' y := hContains z' y hzy
    exact False.elim (hFTriangleFree x y z' ⟨hxy, hzyF.symm, hxzF.symm⟩)

/-- Away from the root link, the completion agrees exactly with the original old graph. -/
theorem completion_agrees_off_root_link
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (R X : Finset V)
    (hRootOutside : v ∉ R)
    (hAllOtherInR : ∀ z, z ≠ v → z ∈ R)
    (hX : ∀ x, x ∈ X ↔ G.Adj v x)
    (F : SimpleGraph {x // x ∈ R}) [DecidableRel F.Adj]
    (hContains : ∀ x y, G.Adj x.1 y.1 → F.Adj x y)
    (hFTriangleFree : ∀ x y z, ¬ (F.Adj x y ∧ F.Adj y z ∧ F.Adj z x))
    (hGMaximal : ∀ x y, x ≠ y → ¬ G.Adj x y →
      ∃ z, G.Adj x z ∧ G.Adj z y)
    {x y : {x // x ∈ R}}
    (hOutside : x.1 ∉ X ∨ y.1 ∉ X) :
    F.Adj x y ↔ G.Adj x.1 y.1 := by
  constructor
  · intro hF
    by_contra hG
    have hLink := added_completion_edge_inside_root_link G v R hRootOutside
      hAllOtherInR F hContains hFTriangleFree hGMaximal hF hG
    rcases hOutside with hx | hy
    · exact hx ((hX x.1).2 hLink.1)
    · exact hy ((hX y.1).2 hLink.2)
  · exact hContains x y

/-- The old root-neighborhood is independent in any triangle-free graph. -/
theorem root_link_independent_of_triangle_free
    {V : Type*} (G : SimpleGraph V)
    (hNoTriangle : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (v x y : V) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    ¬ G.Adj x y := by
  intro hxy
  exact hNoTriangle x y v ⟨hxy, hvy.symm, hvx⟩

/-- Insert one root adjacent to X, after deleting all completion edges internal to X. -/
def rootInsertionGraph {W : Type*} (F : SimpleGraph W)
    (X : Finset W) : SimpleGraph (Sum W Unit) where
  Adj a b := match a, b with
    | .inl x, .inl y => F.Adj x y ∧ ¬ (x ∈ X ∧ y ∈ X)
    | .inl x, .inr _ => x ∈ X
    | .inr _, .inl y => y ∈ X
    | .inr _, .inr _ => False
  symm := ⟨fun {a b : Sum W Unit} hab => by
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        rcases hab with ⟨hxy, hnot⟩
        refine ⟨hxy.symm, ?_⟩
        intro hyx
        exact hnot ⟨hyx.2, hyx.1⟩
      | inr u => exact hab
    | inr u =>
      cases b with
      | inl y => exact hab
      | inr u => exact hab⟩
  loopless := ⟨fun (a : Sum W Unit) h => by
    cases a with
    | inl x => exact F.loopless.irrefl x h.1
    | inr u => exact h⟩

/-- Split off v as the new root and identify every other vertex with its old-label subtype. -/
noncomputable def rootSplitEquiv
    {V : Type*} [DecidableEq V] (v : V) (R : Finset V)
    (hRootOutside : v ∉ R)
    (hAllOtherInR : ∀ z, z ≠ v → z ∈ R) :
    Sum {x // x ∈ R} Unit ≃ V where
  toFun := Sum.elim (fun x => x.1) (fun _ => v)
  invFun := fun y => if h : y = v then Sum.inr () else Sum.inl ⟨y, hAllOtherInR y h⟩
  left_inv := by
    intro a
    cases a with
    | inl x =>
      dsimp
      by_cases h : x.1 = v
      · exact False.elim (hRootOutside (h ▸ x.2))
      · simp [h]
    | inr u => simp
  right_inv := by
    intro y
    by_cases h : y = v
    · subst y
      simp
    · simp [h]

/-- The one-step deletion/completion/reinsertion coverage theorem. It gives an isomorphism from
the generator's insertion graph to the original maximal triangle-free graph. The completion
itself can be supplied by `exists_maximal_triangle_free_extension`. -/
noncomputable def root_insertion_iso_of_completion
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (R : Finset V) (hRootOutside : v ∉ R)
    (hAllOtherInR : ∀ z, z ≠ v → z ∈ R)
    (X : Finset {x // x ∈ R})
    (hX : ∀ x, x ∈ X ↔ G.Adj v x.1)
    (F : SimpleGraph {x // x ∈ R})
    (hOld : ∀ x y, x ∉ X ∨ y ∉ X →
      (F.Adj x y ↔ G.Adj x.1 y.1))
    (hXind : ∀ x y, x ∈ X → y ∈ X → ¬ G.Adj x.1 y.1) :
    rootInsertionGraph F X ≃g G := by
  let e := rootSplitEquiv v R hRootOutside hAllOtherInR
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      by_cases hx : x ∈ X
      · by_cases hy : y ∈ X
        · dsimp [e, rootSplitEquiv, rootInsertionGraph]
          change G.Adj x.1 y.1 ↔ (F.Adj x y ∧ ¬ (x ∈ X ∧ y ∈ X))
          constructor
          · intro hG
            exact False.elim ((hXind x y hx hy) hG)
          · intro hIns
            exact (hIns.2 ⟨hx, hy⟩).elim
        · dsimp [e, rootSplitEquiv, rootInsertionGraph]
          simpa [hx, hy] using (hOld x y (Or.inr hy)).symm
      · dsimp [e, rootSplitEquiv, rootInsertionGraph]
        simpa [hx] using (hOld x y (Or.inl hx)).symm
    | inr u =>
      dsimp [e, rootSplitEquiv, rootInsertionGraph]
      change G.Adj x.1 v ↔ x ∈ X
      simpa [G.adj_comm] using (hX x).symm
  | inr u =>
    cases b with
    | inl y =>
      dsimp [e, rootSplitEquiv, rootInsertionGraph]
      change G.Adj v y.1 ↔ y ∈ X
      exact (hX y).symm
    | inr u =>
      dsimp [e, rootSplitEquiv, rootInsertionGraph]
      change G.Adj v v ↔ False
      exact ⟨G.loopless.irrefl v, False.elim⟩

/-- Root insertion respects an isomorphism of the completed old graphs, with the root link
transported along the vertex equivalence. -/
noncomputable def root_insertion_congr
    {W W' : Type*} [DecidableEq W] [DecidableEq W']
    {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (X : Finset W) :
    rootInsertionGraph F X ≃g
      rootInsertionGraph F' (X.map e.toEquiv.toEmbedding) := by
  let φ : Sum W Unit ≃ Sum W' Unit := e.toEquiv.sumCongr (Equiv.refl Unit)
  have hmem (x : W) : e x ∈ X.map e.toEquiv.toEmbedding ↔ x ∈ X := by
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, hye⟩
      have : y = x := e.injective hye
      simpa [this] using hy
    · intro hx
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  refine { toEquiv := φ, map_rel_iff' := ?_ }
  intro a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      dsimp [φ]
      change (F'.Adj (e x) (e y) ∧
        ¬ (e x ∈ X.map e.toEquiv.toEmbedding ∧ e y ∈ X.map e.toEquiv.toEmbedding)) ↔
        (F.Adj x y ∧ ¬ (x ∈ X ∧ y ∈ X))
      rw [hmem x, hmem y]
      constructor
      · rintro ⟨hadj, hnot⟩
        exact ⟨e.map_rel_iff.mp hadj, hnot⟩
      · rintro ⟨hadj, hnot⟩
        exact ⟨e.map_rel_iff.mpr hadj, hnot⟩
    | inr u =>
      dsimp [φ]
      change e x ∈ X.map e.toEquiv.toEmbedding ↔ x ∈ X
      exact hmem x
  | inr u =>
    cases b with
    | inl y =>
      dsimp [φ]
      change e y ∈ X.map e.toEquiv.toEmbedding ↔ y ∈ X
      exact hmem y
    | inr u =>
      dsimp [φ]
      change False ↔ False
      rfl

/-- If a completed old graph is replaced by an isomorphic catalogue representative, its root
insertion remains isomorphic to the original graph. This is the compositional step from the
structural deletion theorem to a recursive representative catalogue. -/
noncomputable def root_insertion_replace_completion
    {W W' V : Type*} [DecidableEq W] [DecidableEq W']
    {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (X : Finset W) (G : SimpleGraph V)
    (h : rootInsertionGraph F X ≃g G) :
    rootInsertionGraph F' (X.map e.toEquiv.toEmbedding) ≃g G := by
  exact (root_insertion_congr e X).symm.trans h

/-- Original-graph one-step coverage: deleting a chosen root, completing the induced old graph
to a maximal triangle-free graph, and reinserting the root after removing completion edges
inside its old link recovers the original maximal triangle-free graph up to isomorphism. -/
theorem maximal_graph_covered_by_root_completion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : TriangleFreeRows G)
    (hMaximal : ∀ x y, x ≠ y → ¬ G.Adj x y →
      ∃ z, G.Adj x z ∧ G.Adj z y)
    (v : V) :
    ∃ (R : Finset V) (X : Finset {x // x ∈ R})
      (F : SimpleGraph {x // x ∈ R}),
      (∀ z, z ≠ v → z ∈ R) ∧
      (∀ x, x ∈ X ↔ G.Adj v x.1) ∧
      G.induce (↑R : Set V) ≤ F ∧
      TriangleFreeRows F ∧
      (∀ K : SimpleGraph {x // x ∈ R},
        G.induce (↑R : Set V) ≤ K → TriangleFreeRows K → F ≤ K → K ≤ F) ∧
      (∃ e : rootInsertionGraph F X ≃g G, True) := by
  classical
  let R : Finset V := Finset.univ.erase v
  have hRootOutside : v ∉ R := by simp [R]
  have hAllOther : ∀ z, z ≠ v → z ∈ R := by
    intro z hz
    simp [R, hz]
  let X : Finset {x // x ∈ R} := Finset.univ.filter (fun x => G.Adj v x.1)
  have hX : ∀ x, x ∈ X ↔ G.Adj v x.1 := by
    intro x
    simp [X]
  let G0 : SimpleGraph {x // x ∈ R} := G.induce (↑R : Set V)
  have hG0Triangle : TriangleFreeRows G0 := by
    intro x y z hcycle
    exact hTriangle x.1 y.1 z.1 hcycle
  obtain ⟨F, hGF, hFTri, hFMax⟩ := exists_maximal_triangle_free_rows_extension G0 hG0Triangle
  have hContains : ∀ x y, G.Adj x.1 y.1 → F.Adj x y := by
    intro x y hxy
    exact hGF hxy
  have hOld : ∀ x y, x ∉ X ∨ y ∉ X →
      (F.Adj x y ↔ G.Adj x.1 y.1) := by
    intro x y hout
    constructor
    · intro hxyF
      by_contra hxyG
      have hLink := added_completion_edge_inside_root_link G v R hRootOutside
        hAllOther F hContains hFTri hMaximal hxyF hxyG
      rcases hout with hx | hy
      · exact hx ((hX x).2 hLink.1)
      · exact hy ((hX y).2 hLink.2)
    · exact hContains x y
  have hXind : ∀ x y, x ∈ X → y ∈ X → ¬ G.Adj x.1 y.1 := by
    intro x y hx hy hxy
    exact hTriangle v x.1 y.1 ⟨(hX x).1 hx, hxy, ((hX y).1 hy).symm⟩
  refine ⟨R, X, F, hAllOther, hX, hGF, hFTri, hFMax, ?_⟩
  exact ⟨root_insertion_iso_of_completion G v R hRootOutside hAllOther X hX F hOld hXind, trivial⟩

#print axioms added_completion_edge_inside_root_link
#print axioms completion_agrees_off_root_link
#print axioms root_link_independent_of_triangle_free
#print axioms exists_maximal_triangle_free_extension
#print axioms exists_maximal_triangle_free_rows_extension
#print axioms rootSplitEquiv
#print axioms root_insertion_iso_of_completion
#print axioms root_insertion_congr
#print axioms root_insertion_replace_completion
#print axioms maximal_graph_covered_by_root_completion

end Erdos151.Order67.Generalisation12.Luna
