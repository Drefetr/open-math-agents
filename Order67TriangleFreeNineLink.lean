import Order67ResidualRootBudget
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! An edge cap for a nine-vertex triangle-free link of maximum degree four. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem adjacent_degree_sum_le_edge_card_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {x y : V} (hxy : B.Adj x y) :
    B.degree x + B.degree y ≤ B.edgeFinset.card + 1 := by
  let X := B.incidenceFinset x
  let Y := B.incidenceFinset y
  have hUnion : (X ∪ Y).card ≤ B.edgeFinset.card :=
    card_le_card (union_subset (B.incidenceFinset_subset x) (B.incidenceFinset_subset y))
  have hInter : (X ∩ Y).card ≤ 1 := by
    have hSub : X ∩ Y ⊆ {s(x, y)} := by
      intro e he
      obtain ⟨hx, hy⟩ := mem_inter.mp he
      change e ∈ B.incidenceFinset x at hx
      change e ∈ B.incidenceFinset y at hy
      rw [B.incidenceFinset_eq_filter] at hx hy
      exact mem_singleton.mpr ((Sym2.mem_and_mem_iff hxy.ne).mp ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)
    simpa using card_le_card hSub
  have hCard := card_union_add_card_inter X Y
  dsimp only [X, Y] at hCard hUnion hInter
  rw [B.card_incidenceFinset_eq_degree, B.card_incidenceFinset_eq_degree] at hCard
  omega

open Classical in
theorem triangle_free_nine_edges_le_seventeen {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hTri : G.CliqueFree 3) (hCap : ∀ x, G.degree x ≤ 4) : G.edgeFinset.card ≤ 17 := by
  by_contra! hLarge
  have hTotal := G.sum_degrees_eq_twice_card_edges
  have hSum := sum_le_sum (s := (univ : Finset (Fin 9))) (fun x _ => hCap x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hTotal] at hSum
  have hEdges : G.edgeFinset.card = 18 := by omega
  have hFour (x : Fin 9) : G.degree x = 4 := by
    have hTop := hCap x
    have hRest := sum_le_sum (s := (univ : Finset (Fin 9)).erase x) (fun y _ => hCap y)
    have hCard : ((univ : Finset (Fin 9)).erase x).card = 8 := by simp
    rw [sum_const, smul_eq_mul, hCard] at hRest
    have hSplit := sum_erase_add (s := (univ : Finset (Fin 9))) (fun y => G.degree y) (mem_univ x)
    omega
  let v : Fin 9 := 0
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hN : N.card = 4 := (G.card_neighborFinset_eq_degree v).trans (hFour v)
  have hNoNear (x : Fin 9) (hx : x ∈ N) (y : Fin 9) (hy : y ∈ N) : ¬ G.Adj x y := by
    intro hxy
    have hvx := (G.mem_neighborFinset _ _).mp hx
    have hvy := (G.mem_neighborFinset _ _).mp hy
    exact hTri {v, x, y} (is3Clique_iff.mpr ⟨v, x, y, hvx, hvy, hxy, rfl⟩)
  have hEmpty (x : Fin 9) (hx : x ∈ N) : (N.filter (G.Adj x)).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (hNoNear x hx))
  have hWidth (x : Fin 9) (hx : x ∈ N) : (S.filter (G.Adj x)).card = 3 := by
    have h := residual_root_neighbor_degree G v x ((G.mem_neighborFinset _ _).mp hx)
    change G.degree x = 1 + (N.filter (G.Adj x)).card + (S.filter (G.Adj x)).card at h
    rw [hFour x, hEmpty x hx] at h
    omega
  have hCross : (∑ x ∈ N, (S.filter (G.Adj x)).card) = 12 := by
    rw [sum_congr rfl hWidth, sum_const, smul_eq_mul, hN]
  have hNearSum : (∑ x ∈ N, (N.filter (G.Adj x)).card) = 0 := sum_eq_zero hEmpty
  rw [residue_internal_degree_sum] at hNearSum
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin 9))).edgeFinset.card +
    (G.induce (S : Set (Fin 9))).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card at hPart
  have hSide : (G.induce (S : Set (Fin 9))).edgeFinset.card = 2 := by
    have hv := hFour v
    omega
  have hEdge : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
    by_contra! hNoEdge
    have hZero : (∑ x ∈ S, (S.filter (G.Adj x)).card) = 0 :=
      sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr (hNoEdge x hx))
    rw [residue_internal_degree_sum, hSide] at hZero
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hEdge
  have hDis : Disjoint (N.filter (G.Adj x)) (N.filter (G.Adj y)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    have hxu := (mem_filter.mp hu).2
    have hyu := (mem_filter.mp hu').2
    exact hTri {x, y, u} (is3Clique_iff.mpr ⟨x, y, u, hxy, hxu, hyu, rfl⟩)
  have hCrossCap : (N.filter (G.Adj x)).card + (N.filter (G.Adj y)).card ≤ 4 := by
    rw [← card_union_of_disjoint hDis, ← hN]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hOrd (t : Fin 9) (ht : t ∈ S) :
      4 = (N.filter (G.Adj t)).card + (S.filter (G.Adj t)).card := by
    have hn := ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp ht)).2
    rw [← hFour t]
    exact residual_root_nonneighbor_degree G v t hn
  let B := G.induce (S : Set (Fin 9))
  let x' : (S : Set (Fin 9)) := ⟨x, hx⟩
  let y' : (S : Set (Fin 9)) := ⟨y, hy⟩
  have hBAdj : B.Adj x' y' := hxy
  have hDegree := adjacent_degree_sum_le_edge_card_add_one B hBAdj
  change (G.induce (S : Set (Fin 9))).degree x' + (G.induce (S : Set (Fin 9))).degree y' ≤
    (G.induce (S : Set (Fin 9))).edgeFinset.card + 1 at hDegree
  rw [induced_degree_eq_card_filter, induced_degree_eq_card_filter, hSide] at hDegree
  change (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card ≤ 2 + 1 at hDegree
  have hxDegree := hOrd x hx
  have hyDegree := hOrd y hy
  omega

end Erdos151.Order67
