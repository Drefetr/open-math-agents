import Order67PEmptyFourMixedLeafTwelve

/-! The high bare edges at the four spokes are a matching into the nonhubs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_matching
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    G.IsIndepSet U ∧
      (∀ u ∈ U, ∀ p ∈ H, Bare G u p →
        p ∈ X ∧ U.filter (G.Adj p) = {u} ∧ H.filter (G.Adj u) = {p}) := by
  intro U X
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 : I.card = 13 := hI.card_eq.trans hAlpha
  have hUI : U ⊆ I :=
    (noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hI.isIndepSet hI13).1
  have hU : G.IsIndepSet U := fun x hx y hy hxy => hI.isIndepSet (hUI hx) (hUI hy) hxy
  refine ⟨hU,?_⟩
  intro u hu p hp hup
  have ⟨huH,hu8⟩ := mem_filter.mp hu
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hp,fun h => hU hu h hup.1.ne hup.1⟩
  obtain ⟨J,hJ,_,hpJ,_,_,_,_,hJU,_⟩ :=
    noP_four_mixed_leaf_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hp hup
  change J ∩ U = U.erase u at hJU
  refine ⟨hpX,?_,?_⟩
  · ext x
    simp only [mem_filter,mem_singleton]
    constructor
    · intro ⟨hxU,hpx⟩
      by_contra hxu
      have hx : x ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨hxu,hxU⟩
      exact hJ hpJ (mem_inter.mp hx).1 hpx.ne hpx
    · rintro rfl
      exact ⟨hu,hup.1.symm⟩
  · ext x
    simp only [mem_filter,mem_singleton]
    constructor
    · exact fun ⟨hxH,hux⟩ =>
        noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
          huH hu8 hp hup x hxH hux
    · rintro rfl
      exact ⟨hp,hup.1⟩

#print axioms noP_four_mixed_matching
end Erdos151.Order67.ThirteenHighThirteen
