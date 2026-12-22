import Order67PEmptyEightBareSinglesPurity
import Order67PEmptyEightOnePairTerminal

/-! Exact selections needed to route witnesses at a double-root terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_bare_singles_double_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b p u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    (∀ y ∈ H, bareDegree G y ≤ 9) →
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    u ∈ F p → p ∈ X → p ≠ a → p ≠ b →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧
      bareContacts G (J \ H) u = 5 ∧ (∀ x, x ≠ u → bareContacts G J x ≤ 2) ∧
      (∀ q ∈ X, q ≠ p → q ≠ a → q ≠ b → F q ⊆ J) ∧
      ((a ∈ J ∧ F b ⊆ J) ∨ (b ∈ J ∧ F a ⊆ J) ∨ (F a ⊆ J ∧ F b ⊆ J)) := by
  intro U X F hGrade hOne hNo ha hb hab hD hu hp hpa hpb
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,hzu,hzp⟩ => hpu.2 ⟨z,hzp,hzu⟩⟩
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨J,hJ,hLoc,hpJ,huJ,hn,ht,hRet,hBudget,_,hk⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hpH hp8 hup
  have hCap := noP_eight_grade_nine_leaf_terminal_no_offroot hG hNo14 hLow hGrade hJ hLoc hn ht huJ
    (mem_inter.mpr ⟨hpJ,hpH⟩) hup hRet.ge
  have hKeep := zero_pair_bare_singles_double_retention hCount hJ ht hOne hNo ha hb hab hD huU
    (mem_inter.mpr ⟨hpJ,hp⟩) hup hpa hpb (hk.imp And.left And.left) hBudget
  have hSym {w t : Fin 67} (h : Bare G w t) : Bare G t w :=
    ⟨h.1.symm,fun ⟨z,hzt,hzw⟩ => h.2 ⟨z,hzw,hzt⟩⟩
  refine ⟨J,hJ,hpJ,hRet,hCap,?_,?_⟩
  · intro q hq hqp hqa hqb w hw
    exact hKeep w (mem_filter.mp hw).1 q hq hqp hqa hqb (hSym (mem_filter.mp hw).2)
  rcases hk with ⟨h5,_⟩ | ⟨h6,_⟩
  · obtain ⟨s,hs,_,_,hS,_,_,_⟩ := zero_pair_k5_bare_singles_centres hUH hCount hOne ha hb hab hD hJ ht h5
    have hKeep5 := zero_pair_k5_retains_leaves_of_omitted_centers (mem_inter.mpr ⟨hpJ,hpH⟩)
      hup hOne hNo huU h5 hBudget
    rcases hS with rfl | rfl
    · refine Or.inl ⟨(mem_inter.mp hs).1,?_⟩
      intro w hw
      exact hKeep5 w (mem_filter.mp hw).1 b hb
        (fun h => hJ (mem_inter.mp hs).1 h hab.1.ne hab.1) (hSym (mem_filter.mp hw).2)
    · refine Or.inr (Or.inl ⟨(mem_inter.mp hs).1,?_⟩)
      intro w hw
      exact hKeep5 w (mem_filter.mp hw).1 a ha
        (fun h => hJ h (mem_inter.mp hs).1 hab.1.ne hab.1) (hSym (mem_filter.mp hw).2)
  · have hKeep6 := zero_pair_k6_double_retains_other_leaves hUH hOne hNo hJ hpJ hp hCount h6 (hD p hp hpa hpb)
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · intro w hw
      exact hKeep6 w (mem_filter.mp hw).1 a ha (fun h => hpa h.symm) (hSym (mem_filter.mp hw).2)
    · intro w hw
      exact hKeep6 w (mem_filter.mp hw).1 b hb (fun h => hpb h.symm) (hSym (mem_filter.mp hw).2)

#print axioms zero_pair_bare_singles_double_terminal
end Erdos151.Order67.ThirteenHighThirteen
