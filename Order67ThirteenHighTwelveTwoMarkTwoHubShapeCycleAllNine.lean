import Order67ThirteenHighTwelveTwoMarkTwoHubShapeCyclePropagation
import Order67ThirteenHighTwelveTwoMarkFourHighPathPropagation

/-! A single grade-nine vertex makes the actual four-high path grade nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (exists_endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_shape_cycle_all_nine
    {G : SimpleGraph (Fin 67)} {H A D C M : Finset (Fin 67)} {a b c d : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (hShape : H = ((A ∪ D) ∪ C) ∪ M)
    (hA2 : A.card = 2) (hD5 : D.card ≤ 5) (hM2 : M.card = 2)
    (hAC : Disjoint A C) (hAM : Disjoint A M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hCind : ∀ T : Finset (Fin 67), T ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hCross : ∀ x ∈ A, ∀ z ∈ D, Bare G x z)
    (hCH : C ⊆ H) (hCsp : ∀ z ∈ C, bareDegree G z = 9 → spokes G H z = 7)
    (hCold : ∀ z ∈ C, bareRow G z ∩ H ⊆ C)
    (hC : C = {a,b,c,d}) (hab : Bare G a b) (hbc : Bare G b c) (hcd : Bare G c d) (hda : Bare G d a)
    (hOne : ∃ z ∈ C, bareDegree G z = 9) : ∀ z ∈ C, bareDegree G z = 9 := by
  apply grade_nine_propagates_four_high_cycle_from_one hC hab hbc hcd hda ?_ hOne
  intro u hu hu9 v hv huv
  obtain ⟨e⟩ := exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have huA : u ∉ A := fun h => (Finset.disjoint_left.mp hAC) h hu
  have hC2 : ((e.J ∩ H) ∩ C).card ≤ 2 := by
    apply hCind _ inter_subset_right
    exact e.independent.mono (by intro z hz; exact (mem_inter.mp (mem_inter.mp hz).1).1)
  have hOld : v ∈ bareRow G u ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,huv⟩,hCH hv⟩
  exact two_hub_shape_cycle_root_propagates ctx ha e (hCH hu) (hCsp u hu hu9) hu9
    hShape hA2 hD5 hM2 huA hAC hAM hDC hDM hCM hC2 hAcap hDcap hCcap hMcap hCross
    (hCold u hu) v hOld

#print axioms two_hub_shape_cycle_all_nine
end Erdos151.Order67.AfterIsolation
