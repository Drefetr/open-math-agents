import Order67ThirteenHighTwelveTwoMarkBareNineTwoHubShapeProfile
import Order67ThirteenHighTwelveTwoMarkBareNineCycleStep

/-! In the physical two-hub shape, a cycle-root endpoint propagates grade nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_shape_cycle_root_propagates
    {G : SimpleGraph (Fin 67)} {H A D C M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H)
    (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hShape : H = ((A ∪ D) ∪ C) ∪ M)
    (hA2 : A.card = 2) (hD5 : D.card ≤ 5) (hM2 : M.card = 2) (huA : u ∉ A)
    (hAC : Disjoint A C) (hAM : Disjoint A M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hC2 : ((e.J ∩ H) ∩ C).card ≤ 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hCross : ∀ x ∈ A, ∀ z ∈ D, Bare G x z)
    (hOld : bareRow G u ∩ H ⊆ C) :
    ∀ v ∈ bareRow G u ∩ H, bareDegree G v = 9 := by
  obtain ⟨hn,hw,hAin,hMin,_,_⟩ := bare_nine_two_hub_shape_terminal_profile ctx ha e hu hu7 hu9
    hShape hA2 hD5 hM2 huA hAC hAM hDC hDM hCM hC2 hAcap hDcap hCcap hMcap hCross
  have hAB : Disjoint A (bareRow G u ∩ H) := hAC.mono_right hOld
  have hMB : Disjoint M (bareRow G u ∩ H) := hCM.symm.mono_right hOld
  have hBcap : ∀ z ∈ bareRow G u ∩ H, bareDegree G z ≤ 9 :=
    fun z hz => hCcap z (hOld hz)
  exact bare_nine_eleven_two_hubs_marks_grade_propagation ctx e hu hu7 hu9 hn hw hAin hMin
    hA2 hM2 hAM hAB hMB hAcap hMcap hBcap

#print axioms two_hub_shape_cycle_root_propagates
end Erdos151.Order67.AfterIsolation
