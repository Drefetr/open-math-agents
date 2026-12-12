import Order67ThirteenHighTwelveSeventeenUniqueTriangles
import Order67ThirteenHighTwelveSeventeenBareNeighbourUnion

/-! At a 42-edge degree-four root, at most two ring/exterior edges are nonbare. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

private theorem bare_symm (a b : Fin 17) : Bare B a b ↔ Bare B b a := by
  constructor <;> intro h
  · exact ⟨h.1.symm,fun ⟨w,hwb,hwa⟩ => h.2 ⟨w,hwa,hwb⟩⟩
  · exact ⟨h.1.symm,fun ⟨w,hwa,hwb⟩ => h.2 ⟨w,hwb,hwa⟩⟩

theorem forty_two_ring_nonbare_cross_at_most_two (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 42) {v : Fin 17} (hv : B.degree v = 4) :
    let N := B.neighborFinset v
    let Y := Bᶜ.neighborFinset v
    (∑ y ∈ Y, (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card) ≤ 2 := by
  let N := B.neighborFinset v
  let Y := Bᶜ.neighborFinset v
  obtain ⟨hY,hEdges,hOrd,f,hMap,hAdj⟩ := h.forty_two_degree_four_ring he hv
  change Finset.map f univ = N at hMap
  change (∑ x ∈ N, (Y.filter (B.Adj x)).card) = 8 at hOrd
  have hBareSub (n : Fin 17) (hn : n ∈ N) :
      (univ : Finset (Fin 17)).filter (Bare B n) ⊆ Y := by
    intro w hw
    have hnAdj : B.Adj v n := (B.mem_neighborFinset _ _).mp hn
    have hnw := (mem_filter.mp hw).2
    have hwNe : v ≠ w := by
      intro heq
      subst w
      exact h.degree_four_has_no_bare_edges hv n ((bare_symm n v).mp hnw)
    have hwNon : ¬ B.Adj v w := by
      intro hvw
      exact hnw.2 ⟨v,hnAdj,hvw⟩
    exact (Bᶜ.mem_neighborFinset _ _).mpr ((B.compl_adj _ _).mpr ⟨hwNe,hwNon⟩)
  have hBareEq (n : Fin 17) (hn : n ∈ N) :
      (univ : Finset (Fin 17)).filter (Bare B n) = Y.filter (Bare B n) := by
    apply Subset.antisymm
    · intro w hw
      exact mem_filter.mpr ⟨hBareSub n hn hw,(mem_filter.mp hw).2⟩
    · exact filter_subset_filter _ (subset_univ Y)
  have hfN (i : Fin 4) : f i ∈ N := by rw [← hMap]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hNon03 : ¬ B.Adj (f 0) (f 3) := by rw [hAdj]; decide
  have hNon12 : ¬ B.Adj (f 1) (f 2) := by rw [hAdj]; decide
  have h03 := AfterIsolation.seventeen_nonadjacent_bare_neighbor_union h.fourFree
    (D := univ) (fun T _ => h.safe T) (by simp) (mem_univ (f 0)) (mem_univ (f 3))
    (fun hh => (by decide : (0 : Fin 4) ≠ 3) (f.injective hh)) hNon03
  have h12 := AfterIsolation.seventeen_nonadjacent_bare_neighbor_union h.fourFree
    (D := univ) (fun T _ => h.safe T) (by simp) (mem_univ (f 1)) (mem_univ (f 2))
    (fun hh => (by decide : (1 : Fin 4) ≠ 2) (f.injective hh)) hNon12
  rw [hBareEq (f 0) (hfN 0),hBareEq (f 3) (hfN 3)] at h03
  rw [hBareEq (f 1) (hfN 1),hBareEq (f 2) (hfN 2)] at h12
  have hPair03 := card_union_le (Y.filter (Bare B (f 0))) (Y.filter (Bare B (f 3)))
  have hPair12 := card_union_le (Y.filter (Bare B (f 1))) (Y.filter (Bare B (f 2)))
  have hc03 : 3 ≤ bareContacts B Y (f 0) + bareContacts B Y (f 3) := by
    change 3 ≤ (Y.filter (Bare B (f 0))).card + (Y.filter (Bare B (f 3))).card
    omega
  have hc12 : 3 ≤ bareContacts B Y (f 1) + bareContacts B Y (f 2) := by
    change 3 ≤ (Y.filter (Bare B (f 1))).card + (Y.filter (Bare B (f 2))).card
    omega
  have hSum : 6 ≤ ∑ n ∈ N, bareContacts B Y n := by
    rw [← hMap,sum_map]
    simp [Fin.sum_univ_succ]
    omega
  have hSplit (n : Fin 17) : bareContacts B Y n +
      (Y.filter fun y => B.Adj n y ∧ ¬ Bare B n y).card = (Y.filter (B.Adj n)).card := by
    have hh := card_filter_add_card_filter_not (s := Y.filter (B.Adj n)) (p := Bare B n)
    have hFirst : (Y.filter (B.Adj n)).filter (Bare B n) = Y.filter (Bare B n) := by
      ext y
      simp only [mem_filter]
      constructor
      · intro hh; exact ⟨hh.1.1,hh.2⟩
      · intro hh; exact ⟨⟨hh.1,hh.2.1⟩,hh.2⟩
    have hSecond : (Y.filter (B.Adj n)).filter (fun y => ¬ Bare B n y) =
        Y.filter (fun y => B.Adj n y ∧ ¬ Bare B n y) := by ext y; simp [and_assoc]
    rw [hFirst,hSecond] at hh
    exact hh
  have hSumSplit := sum_congr rfl (fun n (_ : n ∈ N) => hSplit n)
  rw [sum_add_distrib] at hSumSplit
  have hOther : (∑ n ∈ N, (Y.filter fun y => B.Adj n y ∧ ¬ Bare B n y).card) ≤ 2 := by omega
  have hSwap : (∑ y ∈ Y, (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card) =
      ∑ n ∈ N, (Y.filter fun y => B.Adj n y ∧ ¬ Bare B n y).card := by
    let r : Fin 17 → Fin 17 → Prop := fun y n => B.Adj y n ∧ ¬ Bare B y n
    calc
      _ = ∑ y ∈ Y, (N.bipartiteAbove r y).card := by simp [r,bipartiteAbove]
      _ = ∑ n ∈ N, (Y.bipartiteBelow r n).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
      _ = _ := by
        apply sum_congr rfl
        intro n _
        congr 1
        ext y
        simp [r,bipartiteBelow,B.adj_comm,bare_symm]
  change (∑ y ∈ Y, (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card) ≤ 2
  rw [hSwap]
  exact hOther

#print axioms forty_two_ring_nonbare_cross_at_most_two
end Erdos151.Order67.SafeFiveSeventeen
