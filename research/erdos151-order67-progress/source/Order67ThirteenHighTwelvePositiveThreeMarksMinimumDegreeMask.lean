import Order67ThirteenHighTwelvePositiveThreeMarksMinimumCore
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The physical minimum condition becomes the numerical insertion test. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

theorem minimum_root_row_degree_test
    {G : SimpleGraph (Fin 67)} {U : Finset (Fin 67)} {r : Fin 67}
    {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {e : Fin 9 ↪ Fin 67} {R : Finset (Fin 9)}
    (hr : r ∈ U) (he : univ.map e = U.erase r)
    (hCore : ∀ i j, B.Adj i j ↔ Bare G (e i) (e j))
    (hRow : ∀ i, i ∈ R ↔ Bare G r (e i))
    (hMin : ∀ v ∈ U, R.card ≤ bareContacts G U v) :
    ∀ i, R.card ≤ B.degree i + (if i ∈ R then 1 else 0) := by
  intro i
  have hiU : e i ∈ U := by
    have hh : e i ∈ univ.map e := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rw [he] at hh
    exact (mem_erase.mp hh).2
  have hCount : bareContacts G (univ.map e) (e i) = B.degree i := by
    unfold bareContacts
    rw [filter_map,card_map,← B.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset,Function.comp_apply]
    exact (hCore i j).symm
  have hSingleton : bareContacts G {r} (e i) = if i ∈ R then 1 else 0 := by
    by_cases hi : i ∈ R
    · have hh := (hRow i).mp hi
      have hs : Bare G (e i) r := ⟨hh.1.symm,fun ⟨w,hwi,hwr⟩ => hh.2 ⟨w,hwr,hwi⟩⟩
      simp only [hi,if_true,bareContacts,filter_singleton,if_pos hs,card_singleton]
    · have hs : ¬ Bare G (e i) r := by
        intro hh
        have hf : Bare G r (e i) := ⟨hh.1.symm,fun ⟨w,hwr,hwi⟩ => hh.2 ⟨w,hwi,hwr⟩⟩
        exact hi ((hRow i).mpr hf)
      simp only [hi,if_false,bareContacts,filter_singleton,if_neg hs,card_empty]
  have hDiff : U \ {r} = univ.map e := by
    rw [he]
    ext v
    simp [and_comm]
  have hInter : U ∩ {r} = {r} := by
    ext v
    simp [hr]
  have hPart := bareContacts_partition (G := G) (I := U) (H := {r}) (e i)
  rw [hDiff,hInter,hCount,hSingleton] at hPart
  have hh := hMin (e i) hiU
  omega

#print axioms minimum_root_row_degree_test
end Erdos151.Order67.HighCut
