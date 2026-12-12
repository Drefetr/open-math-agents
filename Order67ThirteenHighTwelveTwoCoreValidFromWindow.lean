import Order67ThirteenHighTwelveIndexedCutCoreDegree

import Order67ThirteenHighTwelveTwoCoreShortagePruning

import Order67ThirteenHighTwelveTwoCoreCodes

import Mathlib.Tactic.FinCases

/-! Actual two-core maximum windows satisfy the numerical catalogue predicate. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical
open MaximumCutTerra

theorem two_core_valid_from_window (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hb : ∀ j, m j < 4)
    (hTri : AtlasTriangleFree (indexedCut (by decide : 2+11=13) B m))
    (hWin : MaxWindowOn (indexedCut (by decide : 2+11=13) B m)
      (initialSelectedCap (indexedCut (by decide : 2+11=13) B m)
        ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))))
      ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))))
    (cap : Fin 13 → Nat)
    (hLeaf : 4 ≤ (((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))).filter
      (fun i => contacts (indexedCut (by decide : 2+11=13) B m) univ i = 1 ∧ 8 ≤ cap i)).card)
    (hSpecial : (((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))).filter
      (fun i => 2 ≤ contacts (indexedCut (by decide : 2+11=13) B m) univ i)).card ≤ 2)
    (hCore : ∃ i, i ∉ ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13))) ∧
      5 ≤ contacts (indexedCut (by decide : 2+11=13) B m) univ i) :
    ∃ d : Nat, d ≤ 1 ∧ (d=1 ↔ B.Adj 0 1) ∧
      TwoCoreCodeValid d (rowMultiplicity m 3) (rowMultiplicity m 1) (rowMultiplicity m 2) := by
  let hw : 2+11=13 := by decide
  let F := indexedCut hw B m
  let S := (univ : Finset (Fin 11)).image (insideLabel hw)
  let d : Nat := if B.Adj 0 1 then 1 else 0
  have hd : d ≤ 1 := by unfold d; split_ifs <;> omega
  have hdEdge : d=1 ↔ B.Adj 0 1 := by simp [d]
  have hEdgeSpecial : d=0 ∨ rowMultiplicity m 3=0 := by
    by_cases he : B.Adj 0 1
    · exact Or.inr (two_core_edge_forces_no_special B m hTri he)
    · exact Or.inl (by simp [d,he])
  obtain ⟨hLeafCount,hSpecialCount⟩ := two_core_leaf_special_count_bounds B m hb cap hLeaf hSpecial
  have hShort := two_core_window_shortage B m hb hWin
  have hAll : rowMultiplicity m 0 + rowMultiplicity m 1 + rowMultiplicity m 2 + rowMultiplicity m 3 = 11 := by
    have hh := count_four_total (List.ofFn m) (by
      intro x hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact hb j)
    simpa [rowMultiplicity] using hh
  have hUniv : (univ : Finset (Fin 2)) = {0,1} := by decide
  have hInternal (i : Fin 2) : ((univ : Finset (Fin 2)).filter (B.Adj i)).card = d := by
    fin_cases i <;> by_cases he : B.Adj 0 1 <;> simp [hUniv,Finset.filter_insert,Finset.filter_singleton,d,he,B.irrefl,B.adj_comm]
  obtain ⟨z,hzS,hzDeg⟩ := hCore
  have hzO : z ∈ (univ : Finset (Fin 13)) \ S := mem_sdiff.mpr ⟨mem_univ _,hzS⟩
  change z ∈ (univ : Finset (Fin 13)) \ ((univ : Finset (Fin 11)).image (insideLabel hw)) at hzO
  rw [indexed_cut_omitted_labels] at hzO
  obtain ⟨i,_,rfl⟩ := mem_image.mp hzO
  rw [indexed_cut_core_total_contacts,hInternal] at hzDeg
  have hCols := two_core_column_contacts B m hb
  have hTen : 5 ≤ d + rowMultiplicity m 3 + rowMultiplicity m 1 ∨
      5 ≤ d + rowMultiplicity m 3 + rowMultiplicity m 2 := by
    fin_cases i
    · change 5 ≤ d + contacts F S (outsideCutLabel hw 0) at hzDeg
      rw [hCols.1] at hzDeg; omega
    · change 5 ≤ d + contacts F S (outsideCutLabel hw 1) at hzDeg
      rw [hCols.2] at hzDeg; omega
  refine ⟨d,hd,hdEdge,?_⟩
  unfold TwoCoreCodeValid
  exact ⟨hd,hSpecialCount,by omega,hEdgeSpecial,hLeafCount,hShort,hTen⟩

#print axioms two_core_valid_from_window
end Erdos151.Order67.RankTwelveSupport
