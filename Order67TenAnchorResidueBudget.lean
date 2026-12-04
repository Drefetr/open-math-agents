import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Order67ResidualDensity
import Order67TenAnchorBudget
import Order67TwelveAnchorFloor

/-! The actual residue and private groups supply the ten-anchor budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Count the internal residue edges by summing their two endpoints. -/
theorem residue_internal_degree_sum (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) :
    (∑ x ∈ R, (R.filter (G.Adj x)).card) = 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card := by
  classical
  let B := G.induce (R : Set (Fin 67))
  have hDegree (x : R) : B.degree x = (R.filter (G.Adj x.val)).card := by
    have hMap : (B.neighborFinset x).map (Function.Embedding.subtype (fun y => y ∈ R)) = R.filter (G.Adj x.val) := by
      ext y
      constructor
      · intro hy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
        exact mem_filter.mpr ⟨a.property, (B.mem_neighborFinset _ _).mp ha⟩
      · intro hy
        obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
        exact mem_map.mpr ⟨⟨y, hyR⟩, (B.mem_neighborFinset _ _).mpr hxy, rfl⟩
    rw [← B.card_neighborFinset_eq_degree, ← hMap, card_map]
  calc
    _ = ∑ x : R, (R.filter (G.Adj x.val)).card := (Finset.sum_coe_sort R _).symm
    _ = ∑ x : R, B.degree x := sum_congr rfl fun x _ => (hDegree x).symm
    _ = _ := B.sum_degrees_eq_twice_card_edges

open Classical in
theorem ten_anchor_sum_ordinary_links {G : SimpleGraph (Fin 67)} (I R : Finset (Fin 67)) :
    (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) = ∑ a ∈ I, (R.filter (G.Adj a)).card := by
  classical
  have hCount (S : Finset (Fin 67)) (x : Fin 67) : (S.filter (G.Adj x)).card =
      ∑ a ∈ S, if G.Adj x a then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  have hOrd (x : Fin 67) : ordinaryNeighbors (G := G) I x = I.filter (G.Adj x) := by
    ext a
    simp [mem_ordinaryNeighbors]
  simp_rw [hOrd, hCount]
  rw [sum_comm]
  simp only [G.adj_comm]

noncomputable def tenAnchorPrivateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) : Fin 5 :=
  ⟨min (privateGroup (G := G) I a).card 4, (min_le_right _ _).trans_lt (by decide)⟩

theorem ten_anchor_private_size_eq {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    {a : Fin 67} (ha : a ∈ I) : (tenAnchorPrivateSize G I a).val = (privateGroup (G := G) I a).card := by
  have h := bare_private_card_le hNo14 hI ha (privateGroup_disjoint_anchors I a)
    (fun p hp => ⟨privateGroup_bare hp, fun j hj => privateGroup_pair_compatible j hj p hp⟩)
  rw [hSize] at h
  exact min_eq_left h

theorem ten_anchor_residue_independent_bound {G : SimpleGraph (Fin 67)} {I J : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : J.card ≤ 3 := by
  have hSafe := safe_union_of_independent hI hInd (G := G) (fun a ha x hx h =>
    residue_misses_anchors (hJ hx) a ha ⟨h.1.symm, fun ⟨z, hzx, hza⟩ => h.2 ⟨z, hza, hzx⟩⟩)
  have hDis : Disjoint I J := disjoint_left.mpr fun _ hx hy => (mem_residue.mp (hJ hy)).1 hx
  have h := hNo14 _ hSafe
  rw [card_union_of_disjoint hDis, hSize] at h
  omega

/-- The order bound for the actual residue follows from the nine-vertex
Ramsey theorem and the forbidden safe fourteen-set. -/
theorem ten_anchor_residue_order_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) : (residue (G := G) I).card ≤ 17 := by
  classical
  let R := residue (G := G) I
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin R.card ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hCl : (G.comap f).CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hCo : (G.comap f)ᶜ.CliqueFree 4 := by
    intro J hJ
    have hJInd : (G.comap f).IsIndepSet J := by simpa only [isClique_compl] using hJ.1
    have hInd : G.IsIndepSet (J.map f) := by
      intro a ha b hb hne hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact hJInd hx hy (fun h => hne (congrArg f h)) hab
    have hJR : J.map f ⊆ R := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact (e y).property
    have hBound := ten_anchor_residue_independent_bound hNo14 hI hSize hJR hInd
    rw [card_map, hJ.2] at hBound
    omega
  exact residual_order_le_seventeen hCl hCo

open Classical in
/-- The actual degree and incidence counts give the numerical profile once
the per-anchor link caps, cross costs, and residual density are supplied. -/
theorem ten_anchor_actual_profiles_of_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) = 62)
    (hEdges : tenAnchorCatalogueFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card)
    (hLinks : ∀ a ∈ I,
      let caps := tenAnchorConditionedLinks (tenAnchorPrivateSize G I a)
      let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
      q < caps.length ∧ ((residue (G := G) I).filter (G.Adj a)).card ≤ caps[q]?.getD 0)
    (hCross : ∀ a ∈ I,
      let R := residue (G := G) I
      let q := (ordinaryUnique (G := G) I R a).card
      tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) q ≤ crossContacts (G := G) I R a) :
    let R := residue (G := G) I
    let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
    TenAnchorTightProfile R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
      (c 0) (c 1) (c 2) (c 3) (c 4) := by
  classical
  let R := residue (G := G) I
  let p := tenAnchorPrivateSize G I
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let cross := ∑ a ∈ I, crossContacts (G := G) I R a
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hSizes : (∑ a ∈ I, (p a).val) = ((univ \ I).filter (fun x => bareContacts G I x = 1)).card :=
    (sum_congr rfl fun _ ha => ten_anchor_private_size_eq hNo14 hI hSize ha).trans (privateGroup_card_sum I)
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 57 := by simp [card_sdiff, hSize]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCovered
  change R.card + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 57 at hCovered
  have hCoverEq : ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 57 - R.card := by omega
  have hSizesBound : (∑ a ∈ I, (p a).val) ≤ 57 - R.card := by
    rw [hSizes]
    have hSub : ((univ \ I).filter fun x => bareContacts G I x = 1) ⊆
        ((univ \ I).filter fun x => bareContacts G I x ≠ 0) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by rw [(mem_filter.mp hx).2]; decide⟩
    exact (card_le_card hSub).trans_eq hCoverEq
  have hPacking := effective_sum_add_bare_private_count (G := G) I
  rw [hPack, ← hSizes, hCoverEq] at hPacking
  have hEffective : 2 * (57 - R.card) - (∑ a ∈ I, (p a).val) = 62 := by omega
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + cross ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum] at hBudget
  have hCap : ordinary ≤ ∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0 := by
    rw [show ordinary = _ from ten_anchor_sum_ordinary_links I R]
    exact sum_le_sum fun a ha => (hLinks a ha).2
  exact ten_anchor_profiles_of_group_budgets I p q (z := R.card)
    (ten_anchor_residue_order_bound hG hNo14 hI hSize) hSize hSizesBound hEffective hEdges
    (fun a ha => (hLinks a ha).1) (ordinary_residue_contacts hLocal).2 hCap (sum_le_sum hCross) hBudget

end Erdos151.Order67
