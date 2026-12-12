import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Deleting a minimum-degree vertex gives an admissible triangle-free extension. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {F : SimpleGraph V} {S : Finset V}

theorem admissible_minimum_degree_extension
    (hTriangle : ∀ a b c, F.Adj a b → F.Adj a c → ¬ F.Adj b c)
    {z : V} (hz : z ∈ S)
    (hMin : ∀ v ∈ S, (S.filter (F.Adj z)).card ≤ (S.filter (F.Adj v)).card) :
    let P := S.erase z
    let U := P.filter (F.Adj z)
    F.IsIndepSet U ∧
      (∀ v ∈ P, U.card ≤ (P.filter (F.Adj v)).card + (if v ∈ U then 1 else 0)) ∧
      (∀ v ∈ P, U.card ≤ (P.filter (F.Adj v)).card + 1) := by
  intro P U
  have hU : U = S.filter (F.Adj z) := by
    ext v
    simp only [U,P,mem_erase,mem_filter]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have hIndependent : F.IsIndepSet U := fun a ha b hb _ =>
    hTriangle z a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hParent (v : V) (hv : v ∈ P) :
      (S.filter (F.Adj v)).card = (P.filter (F.Adj v)).card + (if v ∈ U then 1 else 0) := by
    by_cases hvU : v ∈ U
    · have hzv : F.Adj z v := (mem_filter.mp hvU).2
      have hzs : z ∈ S.filter (F.Adj v) := mem_filter.mpr ⟨hz,hzv.symm⟩
      have hEq : (S.filter (F.Adj v)).erase z = P.filter (F.Adj v) := by
        ext w
        simp only [P,mem_filter,mem_erase]
        tauto
      have hc := card_erase_of_mem hzs
      rw [hEq] at hc
      have hp := card_pos.mpr ⟨z,hzs⟩
      rw [if_pos hvU]
      omega
    · have hzv : ¬ F.Adj z v := fun h => hvU (mem_filter.mpr ⟨hv,h⟩)
      have hEq : S.filter (F.Adj v) = P.filter (F.Adj v) := by
        ext w
        simp only [P,mem_filter,mem_erase]
        exact ⟨fun h => ⟨⟨fun he => hzv (he ▸ h.2).symm,h.1⟩,h.2⟩,
          fun h => ⟨h.1.2,h.2⟩⟩
      rw [hEq,if_neg hvU,add_zero]
  have hProof (v : V) (hv : v ∈ P) :
      U.card ≤ (P.filter (F.Adj v)).card + (if v ∈ U then 1 else 0) := by
    rw [← hParent v hv,hU]
    exact hMin v (mem_erase.mp hv).2
  refine ⟨hIndependent,hProof,?_⟩
  intro v hv
  have h := hProof v hv
  split at h <;> omega

theorem exists_admissible_extension (hS : S.Nonempty)
    (hTriangle : ∀ a b c, F.Adj a b → F.Adj a c → ¬ F.Adj b c) :
    ∃ z ∈ S, let P := S.erase z
      let U := P.filter (F.Adj z)
      F.IsIndepSet U ∧ ∀ v ∈ P,
        U.card ≤ (P.filter (F.Adj v)).card + (if v ∈ U then 1 else 0) := by
  obtain ⟨z,hz,hMin⟩ := exists_min_image S (fun x => (S.filter (F.Adj x)).card) hS
  obtain ⟨hInd,hDegree,_⟩ := admissible_minimum_degree_extension hTriangle hz hMin
  exact ⟨z,hz,hInd,hDegree⟩

#print axioms admissible_minimum_degree_extension
#print axioms exists_admissible_extension
end Erdos151.Order67.RankTenJoint
