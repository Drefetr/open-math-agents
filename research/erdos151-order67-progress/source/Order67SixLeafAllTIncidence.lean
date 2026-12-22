import Order67BarePacking
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Six leaf incidences force nine edges among eight three-valent highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The six leaf-to-`T` bare incidences consume six of the twenty-four
high incidences at the eight `T` vertices. -/
theorem six_leaf_all_t_internal_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    (V T : Finset (Fin n)) (hDisjoint : Disjoint V T)
    (hV : V.card = 6) (hT : T.card = 8)
    (hLeaf : ∀ v ∈ V, bareContacts G T v = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ T) t = 3) :
    (∑ t ∈ T, bareContacts G T t) = 18 := by
  have hCross : (∑ t ∈ T, bareContacts G V t) = 6 := by
    rw [sum_bareContacts_comm]
    calc
      (∑ v ∈ V, bareContacts G T v) = ∑ _ ∈ V, (1 : Nat) :=
        sum_congr rfl hLeaf
      _ = 6 := by simp [hV]
  have hTotal : (∑ t ∈ T, bareContacts G (V ∪ T) t) = 24 := by
    calc
      (∑ t ∈ T, bareContacts G (V ∪ T) t) = ∑ _ ∈ T, (3 : Nat) :=
        sum_congr rfl hDegree
      _ = 24 := by simp [hT]
  have hSplit (t : Fin n) :
      bareContacts G (V ∪ T) t = bareContacts G V t + bareContacts G T t := by
    unfold bareContacts
    rw [filter_union, card_union_of_disjoint
      (hDisjoint.mono (filter_subset _ _) (filter_subset _ _))]
  simp_rw [hSplit] at hTotal
  rw [sum_add_distrib, hCross] at hTotal
  omega

open Classical in
/-- The bare graph induced on the finite subtype of `T`. -/
def sixLeafAllTBareGraph {n : Nat} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    SimpleGraph T where
  Adj x y := Bare G x.val y.val
  symm.symm := by
    rintro _ _ ⟨h, hNoCommon⟩
    exact ⟨h.symm, fun ⟨z, hyz, hxz⟩ => hNoCommon ⟨z, hxz, hyz⟩⟩
  loopless.irrefl := fun _ h => G.irrefl h.1

open Classical in
/-- Degrees in the induced graph equal ambient bare contacts into `T`. -/
theorem six_leaf_all_t_graph_degree {n : Nat} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (x : T) :
    (sixLeafAllTBareGraph G T).degree x = bareContacts G T x.val := by
  let F := sixLeafAllTBareGraph G T
  have hImage : (F.neighborFinset x).image Subtype.val = T.filter (Bare G x.val) := by
    ext y
    simp only [mem_image, mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hxy⟩
      exact ⟨⟨y, hy⟩, hxy, rfl⟩
  rw [← F.card_neighborFinset_eq_degree, ← card_image_of_injective _ Subtype.val_injective,
    hImage]
  rfl

open Classical in
/-- Bare edges have no common neighbor, so the induced bare graph is
triangle-free without assuming triangle-freeness of the ordinary graph. -/
theorem six_leaf_all_t_graph_triangle_free {n : Nat} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : (sixLeafAllTBareGraph G T).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  exact hab.2 ⟨c.val, hac.1.symm, hbc.1.symm⟩

open Classical in
/-- The bare graph on the eight `T` vertices is triangle-free, has nine
edges, and has maximum degree at most three. The input incidence equations
are the graph projections of the six-leaf all-`T` branch. -/
theorem six_leaf_all_t_induced_graph_profile {n : Nat} (G : SimpleGraph (Fin n))
    (V T : Finset (Fin n)) (hDisjoint : Disjoint V T)
    (hV : V.card = 6) (hT : T.card = 8)
    (hLeaf : ∀ v ∈ V, bareContacts G T v = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ T) t = 3) :
    Fintype.card T = 8 ∧ (sixLeafAllTBareGraph G T).edgeFinset.card = 9 ∧
      (∀ x : T, (sixLeafAllTBareGraph G T).degree x ≤ 3) ∧
      (sixLeafAllTBareGraph G T).CliqueFree 3 := by
  let F := sixLeafAllTBareGraph G T
  have hSum : (∑ x : T, F.degree x) = 18 := by
    simp_rw [show ∀ x : T, F.degree x = bareContacts G T x.val from
      fun x => six_leaf_all_t_graph_degree G T x]
    rw [← Finset.sum_subtype T (fun _ => Iff.rfl) (bareContacts G T)]
    exact six_leaf_all_t_internal_degree_sum V T hDisjoint hV hT hLeaf hDegree
  have hEdges : F.edgeFinset.card = 9 := by
    have hh := F.sum_degrees_eq_twice_card_edges
    omega
  have hBound (x : T) : F.degree x ≤ 3 := by
    rw [show F.degree x = bareContacts G T x.val from six_leaf_all_t_graph_degree G T x]
    have hSub : T.filter (Bare G x.val) ⊆ (V ∪ T).filter (Bare G x.val) := by
      intro y hy
      obtain ⟨hyT, hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_union_right _ hyT, hxy⟩
    have hh := card_le_card hSub
    change bareContacts G T x.val ≤ bareContacts G (V ∪ T) x.val at hh
    rw [hDegree x.val x.property] at hh
    exact hh
  exact ⟨by simpa using hT, hEdges, hBound, six_leaf_all_t_graph_triangle_free G T⟩

end Erdos151.Order67
