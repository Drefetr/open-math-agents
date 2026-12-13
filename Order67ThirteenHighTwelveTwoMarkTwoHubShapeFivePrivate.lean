import Order67ThirteenHighTwelveTwoMarkBareNineTwoHubShapeProfile
import Order67ThirteenHighTwelveTwoMarkBareNinePrivateFive

/-! Every genuine nine-grade root in the two-hub shape has five private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint exists_endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_shape_nine_root_five_private
    {G : SimpleGraph (Fin 67)} {H A D C M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hShape : H = ((A ∪ D) ∪ C) ∪ M)
    (hA2 : A.card = 2) (hD5 : D.card ≤ 5) (hM2 : M.card = 2) (huA : u ∉ A)
    (hAC : Disjoint A C) (hAM : Disjoint A M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hCind : ∀ T : Finset (Fin 67), T ⊆ C → G.IsIndepSet T → T.card ≤ 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hSpA : ∀ z ∈ A, spokes G H z ≤ 5)
    (hMarks : (H.filter fun z => spokes G H z = 8) = M)
    (hCross : ∀ x ∈ A, ∀ z ∈ D, Bare G x z) :
    5 ≤ (highBarePrivateFiber G H u).card := by
  obtain ⟨e⟩ := exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hC2 : ((e.J ∩ H) ∩ C).card ≤ 2 := by
    apply hCind _ inter_subset_right
    exact e.independent.mono (by intro z hz; exact (mem_inter.mp (mem_inter.mp hz).1).1)
  obtain ⟨hn,hw,hAin,_,_,_⟩ := bare_nine_two_hub_shape_terminal_profile ctx ha e hu hu7 hu9
    hShape hA2 hD5 hM2 huA hAC hAM hDC hDM hCM hC2 hAcap hDcap hCcap hMcap hCross
  have hk : e.markCount ≤ 2 := by
    have hh := card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)
    change e.markCount ≤ e.marks.card at hh
    have hm : e.marks.card = 2 := by
      change (H.filter fun z => spokes G H z = 8).card = 2
      rw [hMarks,hM2]
    omega
  exact bare_nine_eleven_two_hubs_five_private ctx hH e hu hu7 hu9 hn hw hk hAin hA2 hSpA

#print axioms two_hub_shape_nine_root_five_private
end Erdos151.Order67.AfterIsolation
