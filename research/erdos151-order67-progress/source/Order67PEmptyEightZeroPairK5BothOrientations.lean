import Order67PEmptyEightZeroPairK5Pairing
import Order67PEmptyEightZeroPairK5SelectedCenters
import Order67PEmptyEightZeroPairK5SwappedRow

/-! Apply the checked K5 row exclusion in either single-leaf orientation. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_22211_k5_pairing_row_impossible
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {x A D E d e a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8)) (hUcard : U.card = 8)
    (hUsub : U ⊆ H)
    (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hA : A ∈ J ∩ H) (hAout : A ∉ U) (hxOmit : x ∉ J) (hJ12 : J.card = 12)
    (hAx : Bare G A x) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hSelected : bareContacts G (J \ H) x = 5) (hS7 : (J ∩ H).card = 7)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
      (∑ y ∈ (H \ J).erase x,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card)
    (hk5 : (J ∩ U).card = 5)
    (hPairing :
      (d ∉ J ∧ D ∈ J ∧ e ∈ J) ∨ (e ∉ J ∧ E ∈ J ∧ d ∈ J))
    (hDH : D ∈ H) (hDU : D ∉ U) (hDneA : D ≠ A) (hDneE : D ≠ E)
    (hDone : U.filter (Bare G D) = {d}) (hdBare : Bare G D d)
    (hEH : E ∈ H) (hEU : E ∉ U) (hEneA : E ≠ A) (hEneD : E ≠ D)
    (hEone : U.filter (Bare G E) = {e}) (heBare : Bare G E e)
    (ha₁ : a₁ ∈ H.filter (Bare G A)) (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂)
    (hdNe₁ : D ≠ a₁) (hdNe₂ : D ≠ a₂)
    (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) : False := by
  have hJHsubset {P : Fin 67} (hPsel : P ∈ J ∩ H)
      (hPout : P ∉ U) (hAP : A ≠ P) : J ∩ H ⊆ U ∪ {A, P} := by
    exact zero_pair_k5_selected_centers_exhaust_nonhub_part
      hUsub hk5 hS7 hA hPsel hAout hPout hAP
  rcases hPairing with ⟨hdOmit, hDsel, heSel⟩ | ⟨heOmit, hEsel, hdSel⟩
  · have hScenters : J ∩ H ⊆ U ∪ {A, D} :=
      hJHsubset (P := D) (mem_inter.mpr ⟨hDsel, hDH⟩) hDU hDneA.symm
    have heFilt : e ∈ U.filter (Bare G E) := by rw [hEone]; simp
    have heU : e ∈ U := (mem_filter.mp heFilt).1
    have heS : e ∈ J ∩ H := mem_inter.mpr ⟨heSel, hUsub heU⟩
    have hneA : E ≠ A := hEneA
    have hneD : E ≠ D := hEneD
    have hAneLeaf₁ : E ≠ a₁ := heNe₁
    have hAneLeaf₂ : E ≠ a₂ := heNe₂
    have hRow := zero_pair_nonbare_single_centers_k5_row_excluded
      (D := D) (E := E) (e := e) hDE hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hU hUcard hx hx8 hA hxOmit hJ12 hAx hJ hLocal hSelected hS7 hSlack
      hScenters hAout hEH hEU hneA hneD hEone heS heBare ha₁ ha₂ haNe
      hAneLeaf₁ hAneLeaf₂
    exact hRow hk5
  · have hScenters : J ∩ H ⊆ U ∪ {A, E} :=
      hJHsubset (P := E) (mem_inter.mpr ⟨hEsel, hEH⟩) hEU hEneA.symm
    have hdFilt : d ∈ U.filter (Bare G D) := by rw [hDone]; simp
    have hdU : d ∈ U := (mem_filter.mp hdFilt).1
    have hdS : d ∈ J ∩ H := mem_inter.mpr ⟨hdSel, hUsub hdU⟩
    have hRow := zero_pair_nonbare_single_centers_k5_row_excluded_swapped
      (D := D) (E := E) (d := d) hDE hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hU hUcard hx hx8 hA hxOmit hJ12 hAx hJ hLocal hSelected hS7 hSlack
      hScenters hAout hDH hDU hDneA hDneE hDone hdS hdBare ha₁ ha₂ haNe
      hdNe₁ hdNe₂
    exact hRow hk5

#print axioms zero_pair_nonbare_22211_k5_pairing_row_impossible

end Erdos151.Order67.ThirteenHighThirteen
