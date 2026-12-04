import Order67FourFiveOutsideCut
import Order67FourFiveRootWidthDensity

/-! A tight size-two private group separates a seventeen-vertex graph and a triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_seventy_one_cut {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 20)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 71)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 3) :
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    let U := residue (G := G) I \ T
    T.card = 17 ∧ (∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3) ∧
      G.IsNClique 3 U ∧ ∀ x ∈ T, ∀ y ∈ U, ¬ G.Adj x y := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let U := R \ T
  have hSub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 20 at hOrder
  change crossContacts (G := G) I R a ≤ 3 at hCost
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 71 at hEdges
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ T) (hJI : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJ hJI
    omega
  have hTUpper := clique_free_independence_three_card_le_seventeen hG hInd
  have hT : T.card = 17 := by omega
  have hU : U.card = 3 := by
    change (R \ T).card = 3
    rw [card_sdiff_of_subset hSub, hOrder, hT]
  have hFloor := induced_four_four_edge_floor (floor := 68) hG hT hInd
    (fun _ _ => four_four_seventeen_coarse_floor)
  have hPart := residue_induced_edge_partition (G := G) hSub
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (T : Set (Fin 67))).edgeFinset.card + (G.induce (U : Set (Fin 67))).edgeFinset.card +
    ∑ y ∈ U, (T.filter (G.Adj y)).card at hPart
  have hUCl : G.IsClique (U : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hAdj
    let P : Finset (Fin 67) := {x, y}
    have hPU : P ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have hPC : P.card = 2 := by simp [P, hne]
    have hPI : G.IsIndepSet P := by
      intro i hi j hj hij hadj
      simp only [P, mem_coe, mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact hij rfl
      · exact hAdj hadj
      · exact hAdj hadj.symm
      · exact hij rfl
    have hDis : Disjoint P T := Finset.disjoint_left.mpr fun _ hP hT =>
      (mem_sdiff.mp (hPU hP)).2 hT
    have hWidth := four_five_independent_cut_width hG
      (R := R) (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize)
      (hPU.trans sdiff_subset) hSub hDis hPI (by omega) (by omega)
    rw [hT, hPC, show fourFiveCommonMissCap 2 = 8 by rfl] at hWidth
    have hSum := hWidth.trans (sum_le_sum_of_subset_of_nonneg hPU (fun _ _ _ => Nat.zero_le _))
    omega
  have hDeg (y : Fin 67) (hy : y ∈ U) : (U.filter (G.Adj y)).card = 2 := by
    have hEq : U.filter (G.Adj y) = U.erase y := by
      ext z
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hz, hadj⟩ => ⟨hadj.ne.symm, hz⟩,
        fun ⟨hne, hz⟩ => ⟨hz, hUCl hy hz hne.symm⟩⟩
    rw [hEq, card_erase_of_mem hy, hU]
  have hExact : (G.induce (U : Set (Fin 67))).edgeFinset.card = 3 := by
    have h := residue_internal_degree_sum (G := G) (R := U)
    rw [sum_congr (rfl : U = U) hDeg, sum_const, smul_eq_mul, hU] at h
    omega
  have hSum : (∑ y ∈ U, (T.filter (G.Adj y)).card) = 0 := by omega
  refine ⟨hT, hInd, ⟨hUCl, hU⟩, ?_⟩
  intro x hx y hy hAdj
  have hNonempty := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj.symm⟩⟩
  change 0 < (T.filter (G.Adj y)).card at hNonempty
  have hSingle := single_le_sum (f := fun z => (T.filter (G.Adj z)).card) (fun _ _ => Nat.zero_le _) hy
  change (T.filter (G.Adj y)).card ≤ ∑ z ∈ U, (T.filter (G.Adj z)).card at hSingle
  omega

end Erdos151.Order67
