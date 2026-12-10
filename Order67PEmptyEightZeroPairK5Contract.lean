import Order67PEmptyEightZeroPairTerminalRows
import Order67PEmptyConeTerminal

/-! Explicit K5 exclusion contract for the nonbare single-center branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_single_centers_k5_row_excluded
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {x A D E e a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8)) (hUcard : U.card = 8)
    (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hA : A ∈ J ∩ H) (hxOmit : x ∉ J) (hJ12 : J.card = 12)
    (hAx : Bare G A x)
    (hJ : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J)
    (hSelected : bareContacts G (J \ H) x = 5)
    (hS7 : (J ∩ H).card = 7)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card)
    (hScenters : J ∩ H ⊆ U ∪ {A, D})
    (hAOutside : A ∉ U)
    (hEH : E ∈ H) (hEU : E ∉ U)
    (hEneA : E ≠ A) (hEneD : E ≠ D)
    (hEone : U.filter (Bare G E) = {e})
    (heS : e ∈ J ∩ H) (heBare : Bare G E e)
    (ha₁ : a₁ ∈ H.filter (Bare G A))
    (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) :
    (J ∩ U).card ≠ 5 := by
  intro hk5
  have hv8 : spokes G H A ≠ 8 := by
    intro hA8
    exact hAOutside (by rw [hU]; exact mem_filter.mpr ⟨(mem_inter.mp hA).2, hA8⟩)
  have hU5 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5 := by
    rw [← hU]
    exact hk5
  have hParent : Bare G x A := by
    exact ⟨hAx.1.symm, by
      rintro ⟨w, hwx, hwA⟩
      exact hAx.2 ⟨w, hwA, hwx⟩⟩
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve
    hG hNo14 hJ hLocal hJ12
  have hRaw : 88 ≤ ∑ y ∈ J, bareDegree G y := by
    have hBound := cone_terminal_raw_ge_floor_add_retained hJ
      hxOmit (show A ∈ J ∩ H from hA) hParent hFloor
    change 84 + (bareContacts G (J \ H) x - 1) ≤ ∑ y ∈ J, bareDegree G y at hBound
    rw [hSelected] at hBound
    omega
  have hSlack' := hSlack
  rw [hU] at hSlack'
  exact False.elim (hDE (zero_pair_k5_terminal_row_forces_single_centers_bare
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx8 (mem_inter.mp hA).2 hv8 hParent
    (mem_inter.mp hA).1 hxOmit hJ12 hS7 hRaw hSlack' hU5
    (by simpa [hU] using hScenters) (by simpa [hU] using hAOutside)
    hEH (by simpa [hU] using hEU) hEneA hEneD (by simpa [hU] using hEone)
    heS heBare hA
    ha₁ ha₂ haNe heNe₁ heNe₂))

#print axioms zero_pair_nonbare_single_centers_k5_row_excluded

end Erdos151.Order67.ThirteenHighThirteen
