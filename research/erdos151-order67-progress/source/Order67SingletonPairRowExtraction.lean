import Order67SingletonPairSupports
import Lean.Elab.Tactic.Omega

/-! Exact extraction of nonmark crossings from the two row totals. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

/-- An independent high row with total degree eleven sends eight contacts
to the omitted nonmarks when its leaf cut has size three. -/
theorem singleton_row_nonmark_cut_of_high_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    (W V R S : Finset (Fin n)) (hWV : Disjoint W V) (hSW : S ⊆ W) (hSR : S ⊆ R)
    (hInd : G.IsIndepSet R)
    (hDegree : (∑ x ∈ R, ((W ∪ V).filter (G.Adj x)).card) = 11)
    (hLeafCut : (∑ v ∈ V, (R.filter (G.Adj v)).card) = 3) :
    (∑ w ∈ W \ S, (R.filter (G.Adj w)).card) = 8 := by
  have hCut : (∑ x ∈ R, ((W ∪ V).filter (G.Adj x)).card) =
      ∑ w ∈ W ∪ V, (R.filter (G.Adj w)).card := by
    calc
      _ = ∑ x ∈ R, ((W ∪ V).bipartiteAbove G.Adj x).card := rfl
      _ = ∑ w ∈ W ∪ V, (R.bipartiteBelow G.Adj w).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro w _
        simp only [bipartiteBelow]
        exact congrArg Finset.card (filter_congr (fun z _ => G.adj_comm z w))
  rw [hDegree, sum_union hWV, hLeafCut] at hCut
  have hZero : (∑ w ∈ S, (R.filter (G.Adj w)).card) = 0 := by
    apply sum_eq_zero
    intro w hw
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun y hy hwy => hInd (hSR hw) hy hwy.ne hwy
  have hSplit := sum_sdiff (f := fun w => (R.filter (G.Adj w)).card) hSW
  omega

private theorem four_caps_at_two_are_exact {n : Nat} {G : SimpleGraph (Fin n)}
    (W R D : Finset (Fin n)) (hW : W.card = 8) (hR : R.card = 4)
    (hRW : R ⊆ W)
    (hTotal : (∑ w ∈ W \ R, (D.filter (G.Adj w)).card) = 8)
    (hCap : ∀ w ∈ W \ R, (D.filter (G.Adj w)).card ≤ 2) :
    ∀ w ∈ W \ R, (D.filter (G.Adj w)).card = 2 := by
  have hOutside : (W \ R).card = 4 := by
    have h := card_sdiff_add_card_eq_card hRW
    omega
  intro w hw
  by_contra hn
  have hcap := hCap w hw
  have hlt : (D.filter (G.Adj w)).card < 2 := by omega
  have hStrict := sum_lt_sum hCap ⟨w, hw, hlt⟩
  have hConst : (∑ _w ∈ W \ R, (2 : Nat)) = 8 := by simp [hOutside]
  rw [hTotal, hConst] at hStrict
  omega

/-- Row totals of eight and the singleton-mate leaf contacts force exact
support crossings: one at the opposite singleton mate, two elsewhere. -/
theorem singleton_pair_rows_extract_crossings
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S U LS LU : Finset (Fin n)) (a b : Fin n)
    (hW : W.card = 8) (hFour : S.card = 4) (hUFour : U.card = 4)
    (hSW : S ⊆ W) (hUW : U ⊆ W)
    (hDisjLS : Disjoint LS S) (hDisjLU : Disjoint LU U)
    (hRowSTotal : (∑ w ∈ W \ S, ((LS ∪ S).filter (G.Adj w)).card) = 8)
    (hRowUTotal : (∑ w ∈ W \ U, ((LU ∪ U).filter (G.Adj w)).card) = 8)
    (hCapS : ∀ w ∈ W \ S, ((LS ∪ S).filter (G.Adj w)).card ≤ 2)
    (hCapU : ∀ w ∈ W \ U, ((LU ∪ U).filter (G.Adj w)).card ≤ 2)
    (hLeafS : ∀ w ∈ W \ S, (LS.filter (G.Adj w)).card = if w = b then 1 else 0)
    (hLeafU : ∀ w ∈ W \ U, (LU.filter (G.Adj w)).card = if w = a then 1 else 0) :
    (∀ w ∈ W \ S, (S.filter (G.Adj w)).card = if w = b then 1 else 2) ∧
    (∀ w ∈ W \ U, (U.filter (G.Adj w)).card = if w = a then 1 else 2) := by
  have hExactS := four_caps_at_two_are_exact W S (LS ∪ S) hW hFour hSW hRowSTotal hCapS
  have hExactU := four_caps_at_two_are_exact W U (LU ∪ U) hW hUFour hUW hRowUTotal hCapU
  constructor
  · intro w hw
    have hRowDisj : Disjoint (LS.filter (G.Adj w)) (S.filter (G.Adj w)) := by
      apply Finset.disjoint_left.mpr
      intro z hzL hzS
      exact (Finset.disjoint_left.mp hDisjLS) (mem_filter.mp hzL).1 (mem_filter.mp hzS).1
    have hAdd : ((LS ∪ S).filter (G.Adj w)).card =
        (LS.filter (G.Adj w)).card + (S.filter (G.Adj w)).card := by
      rw [filter_union, card_union_of_disjoint hRowDisj]
    rw [hExactS w hw, hLeafS w hw] at hAdd
    by_cases hwb : w = b <;> simp [hwb] at hAdd ⊢ <;> omega
  · intro w hw
    have hRowDisj : Disjoint (LU.filter (G.Adj w)) (U.filter (G.Adj w)) := by
      apply Finset.disjoint_left.mpr
      intro z hzL hzU
      exact (Finset.disjoint_left.mp hDisjLU) (mem_filter.mp hzL).1 (mem_filter.mp hzU).1
    have hAdd : ((LU ∪ U).filter (G.Adj w)).card =
        (LU.filter (G.Adj w)).card + (U.filter (G.Adj w)).card := by
      rw [filter_union, card_union_of_disjoint hRowDisj]
    rw [hExactU w hw, hLeafU w hw] at hAdd
    by_cases hwa : w = a <;> simp [hwa] at hAdd ⊢ <;> omega

/-- The row extraction composes with the shared-support obstruction: a
nonmark of support degree at least four is impossible. -/
theorem singleton_pair_rows_support_bound
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W V S U LS LU : Finset (Fin n)) (a b : Fin n)
    (hTriangleFree : G.CliqueFree 3)
    (hW : W.card = 8) (hFour : S.card = 4) (hUFour : U.card = 4)
    (hSW : S ⊆ W) (hUW : U ⊆ W)
    (hWV : Disjoint W V) (hLS : LS ⊆ V) (hLU : LU ⊆ V)
    (hIndS : G.IsIndepSet (LS ∪ S : Finset (Fin n)))
    (hIndU : G.IsIndepSet (LU ∪ U : Finset (Fin n)))
    (haS : a ∈ S) (haU : a ∉ U) (hbU : b ∈ U) (hbS : b ∉ S)
    (hDegreeS : (∑ x ∈ LS ∪ S, ((W ∪ V).filter (G.Adj x)).card) = 11)
    (hDegreeU : (∑ x ∈ LU ∪ U, ((W ∪ V).filter (G.Adj x)).card) = 11)
    (hLeafSCut : (∑ v ∈ V, ((LS ∪ S).filter (G.Adj v)).card) = 3)
    (hLeafUCut : (∑ v ∈ V, ((LU ∪ U).filter (G.Adj v)).card) = 3)
    (hCapS : ∀ w ∈ W \ S, ((LS ∪ S).filter (G.Adj w)).card ≤ 2)
    (hCapU : ∀ w ∈ W \ U, ((LU ∪ U).filter (G.Adj w)).card ≤ 2)
    (hLeafS : ∀ w ∈ W \ S, (LS.filter (G.Adj w)).card = if w = b then 1 else 0)
    (hLeafU : ∀ w ∈ W \ U, (LU.filter (G.Adj w)).card = if w = a then 1 else 0)
    (hDegrees : ∀ z ∈ S ∪ U,
      (W.filter (G.Adj z)).card ≤ if z = a ∨ z = b then 1 else 2)
    (d : Fin n) (hdW : d ∈ W) (hdHigh : 4 ≤ (W.filter (G.Adj d)).card) : False := by
  have hRowSTotal := singleton_row_nonmark_cut_of_high_degree_sum W V (LS ∪ S) S
    hWV hSW subset_union_right hIndS hDegreeS hLeafSCut
  have hRowUTotal := singleton_row_nonmark_cut_of_high_degree_sum W V (LU ∪ U) U
    hWV hUW subset_union_right hIndU hDegreeU hLeafUCut
  obtain ⟨hCrossS, hCrossU⟩ := singleton_pair_rows_extract_crossings
    W S U LS LU a b hW hFour hUFour hSW hUW (hWV.symm.mono hLS hSW) (hWV.symm.mono hLU hUW)
    hRowSTotal hRowUTotal hCapS hCapU hLeafS hLeafU
  have hBound := singleton_pair_supports_degree_le_two hTriangleFree W S U a b
    hSW hUW hFour haS haU hbU hbS hDegrees hCrossS hCrossU d hdW
  omega

end Erdos151.Order67
