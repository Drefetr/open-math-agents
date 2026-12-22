import Order67ThirteenHighTwelveNoPTenMixedTerminalSaturatedRound4
/-! Every exterior center is selected in its saturated terminal, so has grade nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_centers_grade_nine_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    ∀ p ∈ H \ H.filter (fun x => spokes G H x = 8),
      spokes G H p = 7 ∧ bareDegree G p = 9 := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  intro p hpX
  change p ∈ X at hpX
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨ hpH,he⟩)
  obtain ⟨ hp7,hp9,u,huU,hup⟩ := rank_twelve_no_p_ten_mixed_all_centers_round4 ctx hH hAlpha hP h10 p hpX
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hCols,hRaw,hAll9,hNoEx⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_saturated_round4 ctx hH hAlpha hP h10
      (mem_filter.mp huU).1 (mem_filter.mp huU).2 hpH hp8 hup.1
  have hpJX : p ∈ J ∩ X := hJX.symm ▸ mem_singleton_self p
  exact ⟨ hp7,hAll9 p (mem_inter.mpr ⟨ (mem_inter.mp hpJX).1,hpH⟩)⟩
#print axioms rank_twelve_no_p_ten_mixed_centers_grade_nine_round4
end Erdos151.Order67
