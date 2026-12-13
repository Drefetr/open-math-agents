import Order67Generalisation09RowMatchingLuna
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! In a regular safe-set extremal graph, every edge is in at most two
triangles. The proof is the exact repeated-row replacement at one common
neighbour. -/

set_option maxHeartbeats 0

namespace Erdos151.Generalisation09

open Finset SimpleGraph

variable {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem regular_edge_common_neighbor_card_le_two
    (hFour : G.CliqueFree 4)
    (hReg : ∀ v, G.degree v = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    (hCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {a b : Fin n} (hab : G.Adj a b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 := by
  classical
  let C := G.neighborFinset a ∩ G.neighborFinset b
  by_contra hLarge
  have hCcard : 3 ≤ C.card := by dsimp [C]; omega
  obtain ⟨T, hTC, hTcard⟩ := Finset.exists_subset_card_eq hCcard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hxC : x ∈ C := hTC (by simp)
  have hyC : y ∈ C := hTC (by simp)
  have hzC : z ∈ C := hTC (by simp)
  have common_nonadjacent (u v : Fin n) (hu : u ∈ C) (hv : v ∈ C)
      (huv : u ≠ v) : ¬ G.Adj u v := by
    intro huvAdj
    have hau : G.Adj a u := (G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu).2
    have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hv).1
    have hbv : G.Adj b v := (G.mem_neighborFinset b v).mp (Finset.mem_inter.mp hv).2
    have hTri : G.IsNClique 3 ({a, b, u} : Finset (Fin n)) :=
      G.is3Clique_triple_iff.mpr ⟨hab, hau, hbu⟩
    have hK4 : G.IsNClique 4 (insert v ({a, b, u} : Finset (Fin n))) :=
      hTri.insert (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hav.symm
        · exact hbv.symm
        · exact huvAdj.symm)
    exact hFour _ hK4
  have hxyAdj : ¬ G.Adj x y := common_nonadjacent x y hxC hyC hxy
  have hxzAdj : ¬ G.Adj x z := common_nonadjacent x z hxC hzC hxz
  have hyzAdj : ¬ G.Adj y z := common_nonadjacent y z hyC hzC hyz
  have haNeB : a ≠ b := hab.ne
  have hCommonPair (u v : Fin n) (hu : u ∈ C) (hv : v ∈ C) :
      {a, b} ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with hta | htb
    · subst t
      apply Finset.mem_inter.mpr
      exact ⟨(G.mem_neighborFinset u a).mpr
        ((G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1).symm,
        (G.mem_neighborFinset v a).mpr
        ((G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hv).1).symm⟩
    · subst t
      apply Finset.mem_inter.mpr
      exact ⟨(G.mem_neighborFinset u b).mpr
        ((G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu).2).symm,
        (G.mem_neighborFinset v b).mpr
        ((G.mem_neighborFinset b v).mp (Finset.mem_inter.mp hv).2).symm⟩
  have hPairCard : ({a, b} : Finset (Fin n)).card = 2 := by simp [haNeB]
  have hRowPair (t : Fin n) (htC : t ∈ C) (hptNe : x ≠ t)
      (hpt : ¬ G.Adj x t) : row G x t = {a, b} := by
    have hSub : {a, b} ⊆ row G x t := hCommonPair x t hxC htC
    have hCodeg : (row G x t).card ≤ 2 := hCodegree x t hptNe hpt
    have hEq : ({a, b} : Finset (Fin n)) = row G x t :=
      Finset.eq_of_subset_of_card_le hSub (by simpa [hPairCard] using hCodeg)
    exact hEq.symm
  have hxyRow : row G x y = {a, b} := hRowPair y hyC hxy hxyAdj
  have hxzRow : row G x z = {a, b} := hRowPair z hzC hxz hxzAdj
  have hxa : a ∈ G.neighborFinset x :=
    (G.mem_neighborFinset x a).mpr
      ((G.mem_neighborFinset a x).mp (Finset.mem_inter.mp hxC).1).symm
  have hxb : b ∈ G.neighborFinset x :=
    (G.mem_neighborFinset x b).mpr
      ((G.mem_neighborFinset b x).mp (Finset.mem_inter.mp hxC).2).symm
  have hyN : y ∉ G.neighborFinset x := by
    intro h
    exact hxyAdj ((G.mem_neighborFinset x y).mp h)
  have hzN : z ∉ G.neighborFinset x := by
    intro h
    exact hxzAdj ((G.mem_neighborFinset x z).mp h)
  exact repeated_adjacent_rows_impossible hFour hNoSafe (hReg x)
    hxa hxb hxb hab hab hyN hzN hyz hxyRow hxzRow

#print axioms regular_edge_common_neighbor_card_le_two

end Erdos151.Generalisation09
