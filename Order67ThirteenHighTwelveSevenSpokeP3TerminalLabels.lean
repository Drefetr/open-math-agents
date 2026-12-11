import Order67ThirteenHighTwelveEightTenTerminalExteriorGrade

/-! An exterior anchor whose high degree is at most four has one of two labels. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_exterior_anchor_degree_two_to_four
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hx : x ∈ (J ∩ H) \ eightTenHighs G H)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v)
    (hxD2 : 2 ≤ bareContacts G H x) (hxD4 : bareContacts G H x ≤ 4) :
    bareDegree G x = 10 ∧ (spokes G H x = 6 ∨ spokes G H x = 7) := by
  obtain ⟨hxS,hxP⟩ := mem_sdiff.mp hx
  have hxH := (mem_inter.mp hxS).2
  have hNoQ (t : Fin 67) (ht : t ∈ H) : bareDegree G t = 11 → spokes G H t ≠ 7 :=
    rank_twelve_seven_eleven_impossible ctx hH hAlpha ht
  obtain ⟨_,_,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hv hJ hJ12 hJ6 hRet hTot
  have hxDef := single_le_sum (s := J ∩ H) (f := fun t => 8 - spokes G H t) (fun _ _ => Nat.zero_le _) hxS
  change 8 - spokes G H x ≤ spokeDeficit G H J at hxDef
  have hx8 := ctx.spokesCap x hxH
  have hx18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
  have hNot10 : ¬ (bareDegree G x = 10 ∧ spokes G H x = 8) :=
    fun ⟨hb,hc⟩ => hxP (mem_filter.mpr ⟨hxH,hc,hb⟩)
  have hxB : bareDegree G x ≤ 9 → spokes G H x = 8 :=
    rank_twelve_eight_ten_terminal_exterior_nine_eight ctx hH hAlpha hv hJ hJ12 hJ6 hRet hTot hx
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  change (ManyHigh.bareRow G x ∩ H).card = bareContacts G H x at hEq
  have hNot11 := hNoQ x hxH
  omega

#print axioms rank_twelve_eight_ten_exterior_anchor_degree_two_to_four
end Erdos151.Order67
