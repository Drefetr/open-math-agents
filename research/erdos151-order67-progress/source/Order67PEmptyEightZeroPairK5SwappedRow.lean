import Order67PEmptyEightZeroPairK5Contract

/-! Symmetric K5 row orientation: the D omitted / E selected case. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_single_centers_k5_row_excluded_swapped
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {x A D E d a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8)) (hUcard : U.card = 8)
    (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hA : A ∈ J ∩ H) (hxOmit : x ∉ J) (hJ12 : J.card = 12)
    (hAx : Bare G A x) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hSelected : bareContacts G (J \ H) x = 5) (hS7 : (J ∩ H).card = 7)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
      (∑ y ∈ (H \ J).erase x,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card)
    (hScenters : J ∩ H ⊆ U ∪ {A, E}) (hAOutside : A ∉ U)
    (hDH : D ∈ H) (hDU : D ∉ U) (hDneA : D ≠ A) (hDneE : D ≠ E)
    (hDone : U.filter (Bare G D) = {d})
    (hdS : d ∈ J ∩ H) (hdBare : Bare G D d)
    (ha₁ : a₁ ∈ H.filter (Bare G A)) (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (hdNe₁ : D ≠ a₁) (hdNe₂ : D ≠ a₂) :
    (J ∩ U).card ≠ 5 := by
  have hSymm : ¬ Bare G E D := by
    intro h
    exact hDE (⟨h.1.symm, by
      rintro ⟨w, hwD, hwE⟩
      exact h.2 ⟨w, hwE, hwD⟩⟩)
  exact zero_pair_nonbare_single_centers_k5_row_excluded
    (D := E) (E := D) (e := d) hSymm hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hU hUcard hx hx8 hA hxOmit hJ12 hAx hJ hLocal hSelected hS7 hSlack
    (by simpa using hScenters) hAOutside hDH hDU hDneA hDneE hDone hdS hdBare
    ha₁ ha₂ haNe hdNe₁ hdNe₂

#print axioms zero_pair_nonbare_single_centers_k5_row_excluded_swapped

end Erdos151.Order67.ThirteenHighThirteen