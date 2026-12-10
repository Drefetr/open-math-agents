import Order67ThirteenHighThirteenPEightDone
import Order67ThirteenHighThirteenPSix

/-! The surviving (10,8) hub counts in the original independence-thirteen graph. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem thirteen_high_top_rank_hub_counts
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
    sevenElevenHighs G H = ∅ ∧
      (eightTenHighs G H = ∅ ∨ (eightTenHighs G H).card = 6 ∨ (eightTenHighs G H).card = 7) := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  have hSpokes := thirteen_thirteen_spokes_le_eight hG hNo14 hLow
  have hQ := seven_eleven_empty hG hNo14 hH hLow (fun v _ => hSpokes v) hAlpha
  refine ⟨hQ, ?_⟩
  by_cases hEmpty : eightTenHighs G H = ∅
  · exact Or.inl hEmpty
  have hMin := P_card_ge_six_of_nonempty hG hNo14 hH hLow
    (fun v _ => hSpokes v) hAlpha hQ (nonempty_iff_ne_empty.mpr hEmpty)
  have hMax := P_card_le_seven hG hNo14 hH hLow (fun v _ => hSpokes v) hAlpha hQ
  right
  change (eightTenHighs G H).card = 6 ∨ (eightTenHighs G H).card = 7
  omega

#print axioms thirteen_high_top_rank_hub_counts

end Erdos151.Order67.ThirteenHighThirteen