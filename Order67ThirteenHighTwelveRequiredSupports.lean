import Order67ThirteenHighTwelveFiniteBareScreen

/-! Finite checks with required high labels fixed in advance. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph

def withRequired (R : Finset (Fin 13)) : List (Finset (Fin 13)) :=
  (atlasListSubsets ((List.finRange 13).filter fun i => decide (i ∉ R))).map (fun T => R ∪ T)

theorem mem_withRequired {R S : Finset (Fin 13)} (hR : R ⊆ S) : S ∈ withRequired R := by
  apply List.mem_map.mpr
  refine ⟨S \ R,atlasListSubsets_complete _ _ ?_,?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true (mem_sdiff.mp hi).2⟩)
  · ext i
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (hR ·) And.left,fun hi => by by_cases hh : i ∈ R <;> tauto⟩

def designated : Finset (Fin 13) := univ.image leafLabel

def designatedMaximumCheck (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ) : Bool :=
  (withRequired designated).any (fun S => atlasIndependentCheck F S &&
    decide (S.card ≤ 12 ∧ (∑ i ∈ S, (7 - (cap i - contacts F univ i))) +
      (∑ i ∈ univ \ S, (2 - contacts F S i)) ≤ 2))

theorem designatedMaximumCheck_of_window {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {S : Finset (Fin 13)} {cap : Fin 13 → ℕ} (h : MaxWindowOn F cap S) (hL : ∀ a, leafLabel a ∈ S) :
    designatedMaximumCheck F cap = true := by
  have hs : designated ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hL j
  exact List.any_eq_true.mpr ⟨S,mem_withRequired hs,Bool.and_eq_true_iff.mpr
    ⟨(atlasIndependentCheck_true_iff F S).mpr h.1,decide_eq_true h.2⟩⟩

theorem infeasible_of_designated_maximum {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (hReject : designatedMaximumCheck F (fun i => initialCap (contacts F univ i)) = false) : ¬ Feasible F := by
  rintro ⟨g,hg,_,_,h⟩
  obtain ⟨S,hS,hL⟩ := (h _ (fun j => (hg j).2.2)).1
  have ht := designatedMaximumCheck_of_window hS hL
  rw [hReject] at ht
  contradiction

end Erdos151.Order67.RankTwelveSupport
