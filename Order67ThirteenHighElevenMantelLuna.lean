import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! The no-leaf Mantel count for the all-grade-nine hub graph. -/

namespace Erdos151.Order67
open SimpleGraph
open Finset

/-- Four units at every nonhub vertex and one extra unit at two distinct
exception vertices give the degree-sum floor used in the Mantel census. -/
theorem sum_ge_four_card_add_two
    {V : Type} [DecidableEq V]
    (Q : Finset V) (d : V → ℕ)
    (hbase : ∀ q ∈ Q, 4 ≤ d q)
    (q₁ q₂ : V) (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂)
    (hd₁ : 5 ≤ d q₁) (hd₂ : 5 ≤ d q₂) :
    4*Q.card+2 ≤ ∑ q ∈ Q, d q := by
  classical
  let w : V → ℕ := fun q => 4 + (if q = q₁ then 1 else 0) + (if q = q₂ then 1 else 0)
  have hpoint (q : V) (hq : q ∈ Q) : w q ≤ d q := by
    by_cases hq1 : q = q₁
    · subst q
      simp [w, hne]
      omega
    · by_cases hq2 : q = q₂
      · subst q
        simp [w, hne.symm]
        omega
      · have h := hbase q hq
        simp [w, hq1, hq2]
        omega
  have hsum := Finset.sum_le_sum (s := Q) hpoint
  have hweight : (∑ q ∈ Q, w q) = 4*Q.card+2 := by
    simp [w, Finset.sum_add_distrib, hq₁, hq₂, Nat.mul_comm]
  omega

/-- If the vertex set is partitioned into P and Q and every P-vertex has
exactly one Q-neighbour, the Q degree sum is the hub crossing count plus
twice the number of internal Q-edges. -/
theorem nonhub_degree_sum_eq_cross_plus_twice_edges
    {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (P Q : Finset V) (e : ℕ)
    (hPartition : P ∪ Q = Finset.univ) (hDisjoint : Disjoint P Q)
    (hCross : ∀ p ∈ P, (Q.filter (F.Adj p)).card = 1)
    (hEdges : (F.induce (Q : Set V)).edgeFinset.card = e) :
    (∑ q ∈ Q, F.degree q) = 2*e+P.card := by
  classical
  let FQ := F.induce (Q : Set V)
  have hInternal (q : V) (hq : q ∈ Q) :
      FQ.degree ⟨q,hq⟩ = (Q.filter (F.Adj q)).card := by
    rw [← FQ.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun w _ => w.val)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨w.property,(FQ.mem_neighborFinset _ _).mp hw⟩
    · intro x hx y hy hxy
      exact Subtype.ext hxy
    · intro x hx
      obtain ⟨hxQ,hxAdj⟩ := Finset.mem_filter.mp hx
      refine ⟨⟨x,hxQ⟩, (FQ.mem_neighborFinset _ _).mpr hxAdj, rfl⟩
  have hInternalSum : (∑ q ∈ Q, (Q.filter (F.Adj q)).card) = 2*e := by
    calc
      (∑ q ∈ Q, (Q.filter (F.Adj q)).card) =
          ∑ q : Q, (Q.filter (F.Adj q.val)).card := (Finset.sum_coe_sort Q _).symm
      _ = ∑ q : Q, FQ.degree q := by
        apply Finset.sum_congr rfl
        intro q _
        exact (hInternal q.val q.property).symm
      _ = 2 * e := by
        calc
          _ = 2 * FQ.edgeFinset.card := FQ.sum_degrees_eq_twice_card_edges
          _ = 2 * e := by rw [hEdges]
  have hCrossSum : (∑ q ∈ Q, (P.filter (F.Adj q)).card) = P.card := by
    have hOrient : (∑ p ∈ P, (Q.filter (F.Adj p)).card) =
        ∑ q ∈ Q, (P.filter (F.Adj q)).card := by
      have hDouble :
          (∑ p ∈ P, (Q.bipartiteAbove (fun x y => F.Adj x y) p).card) =
          ∑ q ∈ Q, (P.bipartiteBelow (fun x y => F.Adj x y) q).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun x y => F.Adj x y)
      calc
        _ = ∑ q ∈ Q, (P.filter (fun p => F.Adj p q)).card := by
              simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using hDouble
        _ = ∑ q ∈ Q, (P.filter (F.Adj q)).card := by
              apply Finset.sum_congr rfl
              intro q hq
              congr 1
              ext p
              simp only [Finset.mem_filter]
              rw [F.adj_comm]
    calc
      (∑ q ∈ Q, (P.filter (F.Adj q)).card) =
          ∑ p ∈ P, (Q.filter (F.Adj p)).card := hOrient.symm
      _ = ∑ p ∈ P, 1 := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hCross p hp
      _ = P.card := by simp
  have hSplit (q : V) (hq : q ∈ Q) :
      F.degree q = (Q.filter (F.Adj q)).card + (P.filter (F.Adj q)).card := by
    rw [← F.card_neighborFinset_eq_degree]
    have hUnion : (Q.filter (F.Adj q)) ∪ (P.filter (F.Adj q)) = F.neighborFinset q := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, F.mem_neighborFinset]
      constructor
      · rintro (⟨hxQ,hxAdj⟩ | ⟨hxP,hxAdj⟩) <;> exact hxAdj
      · intro hxAdj
        have hxPart : x ∈ P ∨ x ∈ Q := by
          have hxUnion : x ∈ P ∪ Q := by rw [hPartition]; simp
          simpa using hxUnion
        rcases hxPart with hxP | hxQ
        · exact Or.inr ⟨hxP,hxAdj⟩
        · exact Or.inl ⟨hxQ,hxAdj⟩
    have hDisjFilters : Disjoint (Q.filter (F.Adj q)) (P.filter (F.Adj q)) := by
      apply Finset.disjoint_left.mpr
      intro x hxQ hxP
      exact (Finset.disjoint_left.mp hDisjoint) (Finset.mem_filter.mp hxP).1
        (Finset.mem_filter.mp hxQ).1
    rw [← hUnion, Finset.card_union_of_disjoint hDisjFilters]
  calc
    (∑ q ∈ Q, F.degree q) =
        ∑ q ∈ Q, ((Q.filter (F.Adj q)).card + (P.filter (F.Adj q)).card) := by
            apply Finset.sum_congr rfl
            intro q hq
            exact hSplit q hq
    _ = 2*e+P.card := by rw [Finset.sum_add_distrib,hInternalSum,hCrossSum]

/-- Mantel's bound in a form convenient for degree-sum accounting. -/
theorem triangle_free_edge_card_mul_four_le
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) : 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  let n := Fintype.card V
  have ht := CliqueFree.card_edgeFinset_le (r := 2) hG
  dsimp [n] at ht
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · have hm : Fintype.card V % 2 = 0 := by simpa [n] using hmod
    rw [hm] at ht
    norm_num at ht
    calc
      4 * G.edgeFinset.card ≤ 4 * (Fintype.card V ^ 2 / 4) := Nat.mul_le_mul_left 4 ht
      _ = (Fintype.card V ^ 2 / 4) * 4 := by omega
      _ ≤ Fintype.card V ^ 2 := Nat.div_mul_le_self _ _
  · have hm : Fintype.card V % 2 = 1 := by simpa [n] using hmod
    rw [hm] at ht
    norm_num at ht
    calc
      4 * G.edgeFinset.card ≤ 4 * ((Fintype.card V ^ 2 - 1) / 4) := Nat.mul_le_mul_left 4 ht
      _ = ((Fintype.card V ^ 2 - 1) / 4) * 4 := by omega
      _ ≤ Fintype.card V ^ 2 - 1 := Nat.div_mul_le_self _ _
      _ ≤ Fintype.card V ^ 2 := Nat.sub_le _ _

/-- The same bound for any induced vertex set, with its finite-set cardinality. -/
theorem triangle_free_induced_edge_card_mul_four_le
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (S : Finset V) :
    4 * (G.induce (S : Set V)).edgeFinset.card ≤ S.card ^ 2 := by
  classical
  have hTri : (G.induce (S : Set V)).CliqueFree 3 := by
    apply (cliqueFree_induce_iff G (S : Set V) 3).mpr
    exact hG.cliqueFreeOn
  have h := triangle_free_edge_card_mul_four_le (G.induce (S : Set V)) hTri
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [hcard] at h
  exact h

/-- Scalar consequence of the no-leaf crossing count plus Mantel: the
nonhub count is 2, 3, or 7. -/
theorem no_leaf_mantel_count_cases (n m e : ℕ)
    (hsize : n + m = 13) (hm : 6 ≤ m) (hn : 2 ≤ n)
    (hcross : 4*n+2 ≤ 2*e+m) (hmantel : 4*e ≤ n*n) :
    n = 2 ∨ (n = 3 ∧ e = 2) ∨ (n = 7 ∧ e = 12) := by
  have hu : n ≤ 7 := by omega
  interval_cases n <;> norm_num at hmantel <;> omega

/-- For seven or more hubs, the only scalar no-leaf candidates are the
two- and three-nonhub cases. -/
theorem no_leaf_mantel_large_hub_cases (n m e : ℕ)
    (hsize : n + m = 13) (hm : 7 ≤ m) (hn : 2 ≤ n)
    (hcross : 4*n+2 ≤ 2*e+m) (hmantel : 4*e ≤ n*n) :
    n = 2 ∨ (n = 3 ∧ e = 2) := by
  rcases no_leaf_mantel_count_cases n m e hsize (by omega) hn hcross hmantel with h2 | h3 | h7
  · exact Or.inl h2
  · exact Or.inr h3
  · omega

/-- Graph-side Mantel transfer. Here `P` is the hub set, `Q` its complement,
`e` counts edges induced by `Q`, and the two sum hypotheses are the degree
accounting supplied by a no-leaf hub profile. -/
theorem no_leaf_graph_mantel_count_cases
    {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hF : F.CliqueFree 3) (P Q : Finset V) (e : ℕ)
    (hSize : P.card + Q.card = 13) (hHubs : 6 ≤ P.card)
    (hNonhubs : 2 ≤ Q.card)
    (hPartition : P ∪ Q = Finset.univ) (hDisjoint : Disjoint P Q)
    (hCross : ∀ p ∈ P, (Q.filter (F.Adj p)).card = 1)
    (hEdges : (F.induce (Q : Set V)).edgeFinset.card = e)
    (hQmin : ∀ q ∈ Q, 4 ≤ F.degree q)
    (q₁ q₂ : V) (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂)
    (hd₁ : 5 ≤ F.degree q₁) (hd₂ : 5 ≤ F.degree q₂) :
    Q.card = 2 ∨ (Q.card = 3 ∧ e = 2) ∨ (Q.card = 7 ∧ e = 12) := by
  classical
  have hDegreeLower := sum_ge_four_card_add_two Q (fun q => F.degree q)
    hQmin q₁ q₂ hq₁ hq₂ hne hd₁ hd₂
  have hDegreeSum := nonhub_degree_sum_eq_cross_plus_twice_edges
    F P Q e hPartition hDisjoint hCross hEdges
  have hMantel := triangle_free_induced_edge_card_mul_four_le F hF Q
  have hEdge : 4*e ≤ Q.card*Q.card := by
    rw [← hEdges]
    simpa [pow_two] using hMantel
  have hCross : 4*Q.card+2 ≤ 2*e+P.card := by omega
  have hs : Q.card + P.card = 13 := by omega
  exact no_leaf_mantel_count_cases Q.card P.card e hs hHubs hNonhubs hCross hEdge

/-- The exceptional-case conclusions used after the Mantel classification. -/
theorem no_leaf_mantel_case_elimination (n m e : ℕ)
    (hsize : n + m = 13) (hm : 6 ≤ m) (hn : 2 ≤ n)
    (hcross : 4*n+2 ≤ 2*e+m) (hmantel : 4*e ≤ n*n)
    (h2 : n = 2 → ∃ left right edges, left+right=11 ∧
      2*left=edges ∧ 2*right=edges)
    (h3 : n = 3 → ∃ degree, 4≤degree ∧ degree+1≤3)
    (h7 : n = 7 → ∃ left right edges e' x,
      left+right=6 ∧ 2*left=edges ∧ 2*right=edges ∧
      left+x=5 ∧ x+e'=12 ∧ 4*e'≤6*6) : False := by
  rcases no_leaf_mantel_count_cases n m e hsize hm hn hcross hmantel with hN2 | ⟨hN3,hE3⟩ | ⟨hN7,hE7⟩
  · obtain ⟨left,right,edges,hsum,hl,hr⟩ := h2 hN2
    omega
  · obtain ⟨degree,hdeg,hcap⟩ := h3 hN3
    omega
  · obtain ⟨left,right,edges,e',x,hsum,hl,hr,hdegree,hdelete,hm'⟩ := h7 hN7
    omega

#print axioms sum_ge_four_card_add_two
#print axioms nonhub_degree_sum_eq_cross_plus_twice_edges
#print axioms triangle_free_edge_card_mul_four_le
#print axioms triangle_free_induced_edge_card_mul_four_le
#print axioms no_leaf_mantel_count_cases
#print axioms no_leaf_mantel_large_hub_cases
#print axioms no_leaf_graph_mantel_count_cases
#print axioms no_leaf_mantel_case_elimination

end Erdos151.Order67
