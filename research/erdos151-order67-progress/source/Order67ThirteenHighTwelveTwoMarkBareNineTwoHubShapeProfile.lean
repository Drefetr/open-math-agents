import Order67ThirteenHighTwelveTwoMarkBareNineNoHubsSupport
import Order67ThirteenHighTwelveTwoMarkBareNineHubSupportOriginal

/-! A physical K2,5 plus four-cycle support forces the eleven-hub profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_two_hub_shape_terminal_profile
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
    (hCross : ∀ x ∈ A, ∀ z ∈ D, Bare G x z) :
    e.J.card = 11 ∧ e.width = 6 ∧ A ⊆ e.J ∩ H ∧ M ⊆ e.J ∩ H ∧
      e.raw = 79 ∧ e.lowExcess = 0 := by
  let S := e.J ∩ H
  have hWhich (z : Fin 67) (hz : z ∈ S) : z ∈ A ∨ z ∈ D ∨ z ∈ C ∨ z ∈ M := by
    have hzH := (mem_inter.mp hz).2
    rw [hShape] at hzH
    simp only [mem_union] at hzH
    tauto
  by_cases hHub : ∃ x ∈ A, x ∈ e.J
  · obtain ⟨x,hxA,hxJ⟩ := hHub
    have hNoD (z : Fin 67) (hz : z ∈ S) : z ∉ D := by
      intro hzD
      have hb := hCross x hxA z hzD
      exact (e.independent hxJ (mem_inter.mp hz).1 hb.1.ne) hb.1
    have hSplit : S = ((S ∩ A) ∪ (S ∩ C)) ∪ (S ∩ M) := by
      ext z
      simp only [mem_union,mem_inter]
      constructor
      · intro hz
        have h := hWhich z hz
        have hnd := hNoD z hz
        tauto
      · tauto
    exact bare_nine_hub_cycle_mark_support_profile ctx ha e hu hu7 hu9 hA2 hM2
      hAC hAM hCM hSplit hC2 hAcap hCcap hMcap
  · have hAOut : ∀ x ∈ A, x ∉ e.J := by
      intro x hx hxJ
      exact hHub ⟨x,hx,hxJ⟩
    have hNoA (z : Fin 67) (hz : z ∈ S) : z ∉ A := by
      intro hzA
      exact hAOut z hzA (mem_inter.mp hz).1
    have hSplit : S = ((S ∩ D) ∪ (S ∩ C)) ∪ (S ∩ M) := by
      ext z
      simp only [mem_union,mem_inter]
      constructor
      · intro hz
        have h := hWhich z hz
        have hna := hNoA z hz
        tauto
      · tauto
    exact (bare_nine_support_cannot_omit_both_hubs ctx ha e hu hu7 hu9 hA2 huA hAOut
      hD5 (by omega) hDC hDM hCM hSplit hC2 hDcap hCcap hMcap hCross).elim

#print axioms bare_nine_two_hub_shape_terminal_profile
end Erdos151.Order67.AfterIsolation
