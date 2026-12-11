import Order67ThirteenHighTwelveNoPSevenIsolatedTerminal
import Order67ThirteenHighTwelveNoPSevenMixedCrossings

/-! The private-holder contradiction excludes seven ordinarily isolated marks. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_seven_isolated_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) : False := by
  apply ThirteenHighThirteen.isolated_eight_spoke_contradiction_of_near_exclusion ctx.fourFree ctx.no14 hH h7.ge hIso
  intro u huH hu8 I hI hSize hWidth hRet
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hJSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  let C := (I \ H).filter (Bare G u)
  have hCsub : C ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hCLost := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
  have hPart := card_sdiff_add_card_inter C J
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxIL,hux⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
  have hLe := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hLe
  have hCcard : C.card = bareContacts G (I \ H) u := rfl
  exact rank_twelve_no_p_seven_isolated_local_near_impossible ctx hH hAlpha hP h7 hIso huH hu8 hJ hLocal
    (by omega) (by omega) (by omega)

open Classical in
theorem rank_twelve_no_p_seven_has_bare_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    ∃ x ∈ X, ∃ y ∈ U, Bare G x y := by
  intro U X
  by_contra! hNo
  have hIso := rank_twelve_no_p_seven_isolated_of_no_bare_mixed ctx hH hAlpha hP h7 hNo
  exact rank_twelve_no_p_seven_isolated_impossible ctx hH hAlpha hP h7
    (fun u huH hu8 => hIso u (mem_filter.mpr ⟨huH,hu8⟩))

#print axioms rank_twelve_no_p_seven_isolated_impossible
#print axioms rank_twelve_no_p_seven_has_bare_mixed_edge
end Erdos151.Order67
