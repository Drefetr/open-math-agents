import Order67PEmptyEightBareSinglesSingleTerminal

/-! A singleton terminal retains the other singleton leaf and both unselected double pairs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_bare_singles_single_retention
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    u ∈ F a →
    ∃ (J : Finset (Fin 67)) (s : Fin 67), s ∈ X ∧ s ≠ a ∧ s ≠ b ∧ a ∈ J ∧ s ∈ J ∧ F b ⊆ J ∧
      (∀ t ∈ X, t ≠ a → t ≠ b → t ≠ s → F t ⊆ J) ∧ (∀ x ∉ H, bareContacts G J x ≤ 2) := by
  intro U X F hOne hNo ha hb hab ha1 hb1 hD hu
  have hUH : U ⊆ H := filter_subset _ _
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  obtain ⟨huU,hau⟩ := mem_filter.mp hu
  have hua := hSym hau
  obtain ⟨J,hJ,haJ,_,_,ht,_,h5,hBudget,hCap,_⟩ :=
    zero_pair_bare_singles_root_width_five hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo ha hb hab ha1 hb1 hD huU hua
  obtain ⟨s,hs,t,ht',hS,hta,htb,hPair⟩ :=
    zero_pair_k5_bare_singles_centres hUH hCount hOne ha hb hab hD hJ ht h5
  rcases hS with rfl | rfl
  · have hbJ : b ∉ J := fun h => hJ haJ h hab.1.ne hab.1
    have hRet := zero_pair_k5_retains_leaves_of_omitted_centers
      (mem_inter.mpr ⟨haJ,(mem_sdiff.mp ha).1⟩) hua hOne hNo huU h5 hBudget
    refine ⟨J,t,(mem_inter.mp ht').2,hta,htb,haJ,(mem_inter.mp ht').1,?_,?_,hCap⟩
    · intro w hw
      exact hRet w (mem_filter.mp hw).1 b hb hbJ (hSym (mem_filter.mp hw).2)
    · intro q hq hqa _ hqt w hw
      have hqJ : q ∉ J := by
        intro h
        have hm : q ∈ J ∩ X := mem_inter.mpr ⟨h,hq⟩
        rw [hPair,mem_insert,mem_singleton] at hm
        exact hm.elim hqa hqt
      exact hRet w (mem_filter.mp hw).1 q hq hqJ (hSym (mem_filter.mp hw).2)
  · exact (hJ haJ (mem_inter.mp hs).1 hab.1.ne hab.1).elim

#print axioms zero_pair_bare_singles_single_retention
end Erdos151.Order67.ThirteenHighThirteen
