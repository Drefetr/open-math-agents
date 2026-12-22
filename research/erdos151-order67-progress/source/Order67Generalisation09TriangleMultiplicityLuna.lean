import Order67Generalisation09RowMatchingLuna
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! A high common neighbour turns repeated edge triangles into a forbidden
safe set of size nine. -/

set_option maxHeartbeats 0

namespace Erdos151.Generalisation09

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Under the mixed degree and codegree hypotheses of G09, every edge is in
at most two triangles. The degree-eight common neighbour is the root for the
repeated-row safe-set contradiction. -/
theorem edge_common_neighbor_card_le_two
    (hFour : G.CliqueFree 4)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ 8)
    (hGrade : ∀ x, G.degree x = 7 ∨ G.degree x = 8)
    (hLowCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      G.degree x = 7 → G.degree y = 7 →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1)
    (hNonedgeCodegree : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {a b : Fin n} (hab : G.Adj a b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 := by
  classical
  let C := G.neighborFinset a ∩ G.neighborFinset b
  by_contra hLarge
  have hCcard : 3 ≤ C.card := by dsimp [C]; omega
  obtain ⟨T, hTC, hTcard⟩ := Finset.exists_subset_card_eq hCcard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hax : G.Adj a x := (G.mem_neighborFinset a x).mp ((Finset.mem_inter.mp (hTC (by simp))).1)
  have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp ((Finset.mem_inter.mp (hTC (by simp))).2)
  have hay : G.Adj a y := (G.mem_neighborFinset a y).mp ((Finset.mem_inter.mp (hTC (by simp))).1)
  have hby : G.Adj b y := (G.mem_neighborFinset b y).mp ((Finset.mem_inter.mp (hTC (by simp))).2)
  have haz : G.Adj a z := (G.mem_neighborFinset a z).mp ((Finset.mem_inter.mp (hTC (by simp))).1)
  have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp ((Finset.mem_inter.mp (hTC (by simp))).2)
  have common_nonadjacent (u v : Fin n) (hu : u ∈ C) (hv : v ∈ C)
      (huv : u ≠ v) : ¬ G.Adj u v := by
    intro huvAdj
    have hau : G.Adj a u := (G.mem_neighborFinset a u).mp ((Finset.mem_inter.mp hu).1)
    have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp ((Finset.mem_inter.mp hu).2)
    have hav : G.Adj a v := (G.mem_neighborFinset a v).mp ((Finset.mem_inter.mp hv).1)
    have hbv : G.Adj b v := (G.mem_neighborFinset b v).mp ((Finset.mem_inter.mp hv).2)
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
  have hxyAdj : ¬ G.Adj x y := common_nonadjacent x y (hTC (by simp)) (hTC (by simp)) hxy
  have hxzAdj : ¬ G.Adj x z := common_nonadjacent x z (hTC (by simp)) (hTC (by simp)) hxz
  have hyzAdj : ¬ G.Adj y z := common_nonadjacent y z (hTC (by simp)) (hTC (by simp)) hyz
  have hxC : x ∈ C := hTC (by simp)
  have hyC : y ∈ C := hTC (by simp)
  have hzC : z ∈ C := hTC (by simp)
  have haNeB : a ≠ b := hab.ne
  have hCommonPair (u v : Fin n) (hu : u ∈ C) (hv : v ∈ C) :
      {a, b} ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with hta | htb
    · apply Finset.mem_inter.mpr
      subst t
      exact ⟨(G.mem_neighborFinset u a).mpr
        ((G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1).symm,
        (G.mem_neighborFinset v a).mpr
        ((G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hv).1).symm⟩
    · apply Finset.mem_inter.mpr
      subst t
      exact ⟨(G.mem_neighborFinset u b).mpr
        ((G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu).2).symm,
        (G.mem_neighborFinset v b).mpr
        ((G.mem_neighborFinset b v).mp (Finset.mem_inter.mp hv).2).symm⟩
  have hPairCard : ({a, b} : Finset (Fin n)).card = 2 := by simp [haNeB]
  have hLowPairContradiction (hx7 : G.degree x = 7) (hy7 : G.degree y = 7) : False := by
    have hSub := hCommonPair x y hxC hyC
    have hTwo : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
      rw [← hPairCard]
      exact Finset.card_le_card hSub
    have hCodeg := hLowCodegree x y hxy hxyAdj hx7 hy7
    omega
  have hRoot : ∃ p q r : Fin n, G.degree p = 8 ∧
      p ∈ C ∧ q ∈ C ∧ r ∈ C ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ¬ G.Adj p q ∧ ¬ G.Adj p r := by
    rcases hGrade x with hx7 | hx8
    · rcases hGrade y with hy7 | hy8
      · exact (hLowPairContradiction hx7 hy7).elim
      · exact ⟨y, x, z, hy8, hyC, hxC, hzC, hxy.symm, hyz, hxz,
          (by intro h; exact hxyAdj h.symm), hyzAdj⟩
    · exact ⟨x, y, z, hx8, hxC, hyC, hzC, hxy, hxz, hyz, hxyAdj, hxzAdj⟩
  obtain ⟨p, q, r, hp8, hpC, hqC, hrC, hpqNe, hprNe, hqr, hpq, hpr⟩ := hRoot
  have hRowPair (t : Fin n) (htC : t ∈ C) (hptNe : p ≠ t) (hpt : ¬ G.Adj p t) :
      row G p t = {a, b} := by
    have hSub : {a, b} ⊆ row G p t := hCommonPair p t hpC htC
    have hCodeg : (row G p t).card ≤ 2 := by
      exact hNonedgeCodegree p t hptNe hpt
    have hEq : ({a, b} : Finset (Fin n)) = row G p t :=
      Finset.eq_of_subset_of_card_le hSub (by simpa [hPairCard] using hCodeg)
    exact hEq.symm
  have hRowsDifferent : row G p q = {a, b} ∧ row G p r = {a, b} :=
    ⟨hRowPair q hqC hpqNe hpq, hRowPair r hrC hprNe hpr⟩
  have hpa : a ∈ G.neighborFinset p :=
    (G.mem_neighborFinset p a).mpr ((G.mem_neighborFinset a p).mp (Finset.mem_inter.mp hpC).1).symm
  have hpb : b ∈ G.neighborFinset p :=
    (G.mem_neighborFinset p b).mpr ((G.mem_neighborFinset b p).mp (Finset.mem_inter.mp hpC).2).symm
  have hqN : q ∉ G.neighborFinset p := by
    intro hq
    exact hpq ((G.mem_neighborFinset p q).mp hq)
  have hrN : r ∉ G.neighborFinset p := by
    intro hr
    exact hpr ((G.mem_neighborFinset p r).mp hr)
  exact repeated_adjacent_rows_impossible hFour hNoSafe hp8 hpa hpb hpb hab hab
    hqN hrN hqr hRowsDifferent.1 hRowsDifferent.2

#print axioms edge_common_neighbor_card_le_two

end Erdos151.Generalisation09
