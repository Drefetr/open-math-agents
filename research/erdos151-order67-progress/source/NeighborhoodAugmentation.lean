import Mathlib

/-!
# A neighborhood augmentation for Erdős Problem 151

The definitions of the clique transversal number and Ramsey independence bound
are adapted from the Formal Conjectures authors' Apache-2.0 sources at 9097e2f:
  https://github.com/google-deepmind/formal-conjectures/tree/9097e2f
This partial result can be checked with Mathlib alone.
-/

namespace Erdos151Attempt

open Finset SimpleGraph

def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  Maximal (fun D : Finset V ↦ G.IsClique (D : Set V)) C ∧ 2 ≤ C.card

def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ C, IsBigMaximalClique G C → ∃ x ∈ C, x ∈ T

noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = k}

noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

/-- Conditions for using an outside vertex alongside the whole neighborhood of `v`. -/
def CanAdjoin {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  ¬ G.Adj v w ∧
  (∀ ⦃x y⦄, G.Adj v x → G.Adj w x → G.Adj v y → G.Adj w y → ¬ G.Adj x y) ∧
  (∀ ⦃x⦄, G.Adj v x → G.Adj w x → ∃ z, G.Adj z w ∧ G.Adj z x)

/-- If two added vertices are adjacent, the edge must lie in an ambient triangle,
and its third vertex must always lie outside the enlarged set. -/
def CanAdjoinPair {V : Type*} (G : SimpleGraph V) (v : V) (I : Finset V)
    (a b : V) : Prop :=
  G.Adj a b →
    (∃ z, G.Adj z a ∧ G.Adj z b) ∧
    ∀ z, G.Adj v z ∨ z ∈ I → ¬ (G.Adj a z ∧ G.Adj b z)

theorem canAdjoinPair_of_independent {V : Type*} {G : SimpleGraph V} {v : V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {a b : V} (ha : a ∈ I) (hb : b ∈ I) :
    CanAdjoinPair G v I a b := by
  intro hab
  exact (hI ha hb hab.ne hab).elim

private theorem maximalClique_has_no_extender {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V}
    (hC : Maximal (fun D : Finset V ↦ G.IsClique (D : Set V)) C)
    (v : V) (hAdj : ∀ x ∈ C, G.Adj v x) : False := by
  have hInsert : G.IsClique (↑(insert v C) : Set V) := by
    rw [coe_insert]
    exact hC.1.insert (fun x hx _ ↦ hAdj x hx)
  have hv : v ∈ C := hC.2 hInsert (subset_insert _ _) (mem_insert_self _ _)
  exact G.irrefl (hAdj v hv)

/-- No maximal clique of size at least two lies in the union of the neighborhood
and a set of vertices satisfying the augmentation conditions. -/
theorem neighborhood_union_avoids {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (I : Finset V)
    (hOutside : ∀ w ∈ I, CanAdjoin G v w)
    (hPairs : ∀ a ∈ I, ∀ b ∈ I, CanAdjoinPair G v I a b) :
    IsCliqueTransversal G ((univ.filter (G.Adj v)) ∪ I)ᶜ := by
  classical
  let N := univ.filter (G.Adj v)
  intro C hC
  by_contra! hMiss
  have hSub : C ⊆ N ∪ I := by
    intro x hx
    simpa only [mem_compl, not_not] using hMiss x hx
  by_cases hInside : C ⊆ N
  · exact maximalClique_has_no_extender hC.1 v
      (fun x hx ↦ (mem_filter.mp (hInside hx)).2)
  · obtain ⟨w, hwC, hwN⟩ := not_subset.mp hInside
    have hwI : w ∈ I := (mem_union.mp (hSub hwC)).resolve_left hwN
    by_cases hSecond : ∃ a ∈ C, a ∈ I ∧ a ≠ w
    · obtain ⟨a, haC, haI, haw⟩ := hSecond
      obtain ⟨⟨z, hzw, hza⟩, hNoTriangle⟩ :=
        hPairs w hwI a haI (hC.1.1 hwC haC haw.symm)
      apply maximalClique_has_no_extender hC.1 z
      intro y hyC
      by_cases hyw : y = w
      · simpa only [hyw] using hzw
      by_cases hya : y = a
      · simpa only [hya] using hza
      have hy : G.Adj v y ∨ y ∈ I :=
        (mem_union.mp (hSub hyC)).imp (fun h ↦ (mem_filter.mp h).2) id
      exact (hNoTriangle y hy
        ⟨hC.1.1 hwC hyC (Ne.symm hyw), hC.1.1 haC hyC (Ne.symm hya)⟩).elim
    obtain ⟨_, hCommon, hTriangle⟩ := hOutside w hwI
    have hOther (x : V) (hx : x ∈ C) (hNe : x ≠ w) :
        G.Adj v x ∧ G.Adj w x := by
      have hwx : G.Adj w x := hC.1.1 hwC hx hNe.symm
      have hxI : x ∉ I := fun hxI ↦ hSecond ⟨x, hx, hxI, hNe⟩
      have hxN : x ∈ N := (mem_union.mp (hSub hx)).resolve_right hxI
      exact ⟨(mem_filter.mp hxN).2, hwx⟩
    have hExists : ∃ x ∈ C, x ≠ w := by
      by_contra! hAll
      have hOne : C ⊆ {w} := fun x hx ↦ mem_singleton.mpr (hAll x hx)
      have hCard := card_le_card hOne
      rw [card_singleton] at hCard
      have hSize := hC.2
      omega
    obtain ⟨x, hxC, hxw⟩ := hExists
    obtain ⟨hvx, hwx⟩ := hOther x hxC hxw
    obtain ⟨z, hzw, hzx⟩ := hTriangle hvx hwx
    apply maximalClique_has_no_extender hC.1 z
    intro y hyC
    by_cases hyw : y = w
    · simpa only [hyw] using hzw
    · obtain ⟨hvy, hwy⟩ := hOther y hyC hyw
      have hyx : y = x := by
        by_contra hNe
        exact hCommon hvy hwy hvx hwx (hC.1.1 hyC hxC hNe)
      simpa only [hyx] using hzx

/-- The transversal bound obtained by augmenting an open neighborhood. -/
theorem cliqueTransversalNumber_le_sub_degree_add {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (I : Finset (Fin n))
    (hOutside : ∀ w ∈ I, CanAdjoin G v w)
    (hPairs : ∀ a ∈ I, ∀ b ∈ I, CanAdjoinPair G v I a b) :
    cliqueTransversalNumber G ≤ n - ((univ.filter (G.Adj v)).card + I.card) := by
  let N := univ.filter (G.Adj v)
  have hDisjoint : Disjoint N I := by
    rw [Finset.disjoint_left]
    exact fun w hwN hwI ↦ (hOutside w hwI).1 (mem_filter.mp hwN).2
  have hHit := neighborhood_union_avoids G v I hOutside hPairs
  have hBound : cliqueTransversalNumber G ≤ (N ∪ I)ᶜ.card := by
    apply csInf_le'
    exact ⟨(N ∪ I)ᶜ, hHit, rfl⟩
  rw [card_compl, Fintype.card_fin, card_union_of_disjoint hDisjoint] at hBound
  exact hBound

/-- A sufficient condition for the conjectured bound, valid at every order. -/
theorem erdos151_of_neighborhood_augmentation {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (I : Finset (Fin n))
    (hOutside : ∀ w ∈ I, CanAdjoin G v w)
    (hPairs : ∀ a ∈ I, ∀ b ∈ I, CanAdjoinPair G v I a b)
    (hSize : H n ≤ (univ.filter (G.Adj v)).card + I.card) :
    cliqueTransversalNumber G ≤ n - H n :=
  (cliqueTransversalNumber_le_sub_degree_add G v I hOutside hPairs).trans
    (Nat.sub_le_sub_left hSize n)

private theorem exists_indep_H_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : ∃ s, G.IsNIndepSet (H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hNonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    change ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet 0 s
    intro F _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hFinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    change ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s at hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hMem : H n ∈ sizes := hNonempty.csSup_mem hFinite
  exact hMem G hG

private theorem exists_indep_H_subtype {V : Type*} (A : Finset V)
    (G : SimpleGraph ↥A) (hG : G.CliqueFree 3) : ∃ s, G.IsNIndepSet (H A.card) s := by
  classical
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let F : SimpleGraph (Fin A.card) := G.comap e
  have hF : F.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Iso.comap e G).toCopy⟩ hG
  obtain ⟨s, hs⟩ := exists_indep_H_fin F hF
  refine ⟨s.map e.toEmbedding, (SimpleGraph.isNIndepSet_iff G (H A.card) _).mpr
    ⟨?_, by simpa using hs.card_eq⟩⟩
  intro x hx y hy hxy hAdj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact hs.isIndepSet hu hv (fun huv ↦ hxy (congrArg e huv)) hAdj

/-- A triangle-free comparison on the eligible outside vertices gives a
Ramsey-sized augmentation. The comparison must contain every bare edge,
contain every edge completing a triangle with the neighborhood, and contain an
edge of every triangle entirely among the eligible vertices. -/
theorem cliqueTransversalNumber_le_sub_degree_add_ramsey {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (A : Finset (Fin n))
    (hOutside : ∀ w ∈ A, CanAdjoin G v w)
    (F : SimpleGraph ↥A) (hF : F.CliqueFree 3)
    (hConflict : ∀ a b : ↥A, G.Adj a b →
      ((¬ ∃ z, G.Adj z a ∧ G.Adj z b) ∨
        (∃ z, G.Adj v z ∧ G.Adj a z ∧ G.Adj b z)) → F.Adj a b)
    (hTriangles : ∀ a b c : ↥A, G.Adj a b → G.Adj a c → G.Adj b c →
      F.Adj a b ∨ F.Adj a c ∨ F.Adj b c) :
    cliqueTransversalNumber G ≤ n - ((univ.filter (G.Adj v)).card + H A.card) := by
  classical
  obtain ⟨J, hJ⟩ := exists_indep_H_subtype A F hF
  let I : Finset (Fin n) := J.map (Function.Embedding.subtype (· ∈ A))
  have hPreimage {x : Fin n} (hx : x ∈ I) : ∃ a ∈ J, (a : Fin n) = x :=
    mem_map.mp hx
  have hIOutside (x : Fin n) (hx : x ∈ I) : CanAdjoin G v x := by
    obtain ⟨a, _, rfl⟩ := hPreimage hx
    exact hOutside a a.property
  have hPairs (x : Fin n) (hx : x ∈ I) (y : Fin n) (hy : y ∈ I) :
      CanAdjoinPair G v I x y := by
    obtain ⟨a, ha, rfl⟩ := hPreimage hx
    obtain ⟨b, hb, rfl⟩ := hPreimage hy
    intro hab
    have hFab : ¬ F.Adj a b :=
      fun h ↦ hJ.isIndepSet ha hb h.ne h
    constructor
    · by_contra hBare
      exact hFab (hConflict a b hab (Or.inl hBare))
    · intro z hz hCommon
      obtain ⟨haz, hbz⟩ := hCommon
      rcases hz with hvz | hzI
      · exact hFab (hConflict a b hab (Or.inr ⟨z, hvz, haz, hbz⟩))
      · obtain ⟨c, hc, rfl⟩ := hPreimage hzI
        rcases hTriangles a b c hab haz hbz with h | h | h
        · exact hFab h
        · exact hJ.isIndepSet ha hc h.ne h
        · exact hJ.isIndepSet hb hc h.ne h
  have hCard : I.card = H A.card := (card_map _).trans hJ.card_eq
  simpa only [hCard] using cliqueTransversalNumber_le_sub_degree_add G v I hIOutside hPairs

/-- The conjectured bound follows when the eligible vertices induce a triangle-free
graph and their guaranteed independent set makes up the neighborhood's deficit. -/
theorem erdos151_of_triangleFree_outside {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (A : Finset (Fin n))
    (hOutside : ∀ w ∈ A, CanAdjoin G v w)
    (hA : (G.induce (A : Set (Fin n))).CliqueFree 3)
    (hSize : H n ≤ (univ.filter (G.Adj v)).card + H A.card) :
    cliqueTransversalNumber G ≤ n - H n := by
  refine (cliqueTransversalNumber_le_sub_degree_add_ramsey G v A hOutside
    (G.induce (A : Set (Fin n))) hA (fun _ _ hab _ ↦ induce_adj.mpr hab) ?_).trans
    (Nat.sub_le_sub_left hSize n)
  exact fun _ _ _ hab _ _ ↦ Or.inl (induce_adj.mpr hab)

#print axioms cliqueTransversalNumber_le_sub_degree_add
#print axioms erdos151_of_neighborhood_augmentation
#print axioms cliqueTransversalNumber_le_sub_degree_add_ramsey
#print axioms erdos151_of_triangleFree_outside

end Erdos151Attempt
