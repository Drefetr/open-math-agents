import Order67PEmptyEightZeroPairK5BothOrientations

/-! Ambient exact-profile caller for the two-orientation K5 exclusion. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_22211_k5_ambient_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {x a d e b₁ b₂ c₁ c₂ A B C D E a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8))
    (hX : H \ H.filter (fun z => spokes G H z = 8) = {A, B, C, D, E})
    (hUProfile : U = {x, a, d, e, b₁, b₂, c₁, c₂})
    (hxa : x ≠ a)
    (hCoreB : ({x, a, b₁, b₂} : Finset (Fin 67)).card = 4)
    (hCoreC : ({x, a, c₁, c₂} : Finset (Fin 67)).card = 4)
    (hCoreD : ({x, a, d, e} : Finset (Fin 67)).card = 4)
    (hCenterNodup : ([A, B, C, D, E] : List (Fin 67)).Nodup)
    (hOne : ∀ z ∈ H.filter (fun y => spokes G H y = 8), bareContacts G H z = 1)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hAx : Bare G A x) (hAa : Bare G A a)
    (hBb₁ : Bare G B b₁) (hBb₂ : Bare G B b₂)
    (hCc₁ : Bare G C c₁) (hCc₂ : Bare G C c₂)
    (hDd : Bare G D d) (hEe : Bare G E e)
    (hDOne : (H.filter (fun y => spokes G H y = 8)).filter (Bare G D) = {d})
    (hEOne : (H.filter (fun y => spokes G H y = 8)).filter (Bare G E) = {e})
    (hAout : A ∉ U)
    (hA : A ∈ J ∩ H) (hxOmit : x ∉ J) (hJ12 : J.card = 12)
    (hAx' : Bare G A x) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hSelected : bareContacts G (J \ H) x = 5) (hS7 : (J ∩ H).card = 7)
    (hk5 : (J ∩ U).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
      (∑ y ∈ (H \ J).erase x,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card)
    (hDH : D ∈ H) (hDU : D ∉ U) (hDneA : D ≠ A) (hDneE : D ≠ E)
    (hEH : E ∈ H) (hEU : E ∉ U) (hEneA : E ≠ A) (hEneD : E ≠ D)
    (ha₁ : a₁ ∈ H.filter (Bare G A)) (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂)
    (hdNe₁ : D ≠ a₁) (hdNe₂ : D ≠ a₂)
    (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) : False := by
  have hUeq : H.filter (fun z => spokes G H z = 8) =
      {x, a, d, e, b₁, b₂, c₁, c₂} := by simpa [hU] using hUProfile
  have hk5Filter : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5 := by rw [← hU]; exact hk5
  have hSlackFilter := hSlack
  rw [hU] at hSlackFilter
  have hPairing := zero_pair_k5_pairing_omits_single_leaf
    hCount hUeq hX hxa hCoreB hCoreC hCoreD hCenterNodup hOne hNoPair
    hAx hAa hBb₁ hBb₂ hCc₁ hCc₂ hDd hEe hJ (mem_inter.mp hA).1 hxOmit hk5Filter hSlackFilter
  have hUcard : U.card = 8 := by rw [hU]; exact hCount
  have hUsub : U ⊆ H := by rw [hU]; exact filter_subset _ _
  have hxFilter : x ∈ H.filter (fun z => spokes G H z = 8) := by
    rw [← hU, hUProfile]; simp
  exact zero_pair_nonbare_22211_k5_pairing_row_impossible
    hDE hG hNo14 hH hLow hSpokes hAlpha hP hCount hU hUcard hUsub
    (mem_filter.mp hxFilter).1 (mem_filter.mp hxFilter).2
    hA hAout hxOmit hJ12 hAx' hJ hLocal hSelected hS7 hSlack hk5 hPairing
    hDH hDU hDneA hDneE (by simpa [hU] using hDOne) hDd
    hEH hEU hEneA hEneD (by simpa [hU] using hEOne) hEe
    ha₁ ha₂ haNe hdNe₁ hdNe₂ heNe₁ heNe₂

#print axioms zero_pair_nonbare_22211_k5_ambient_terminal_impossible

end Erdos151.Order67.ThirteenHighThirteen
