import Order67ThirteenHighTenCrossBudget
import Order67ThirteenHighTenExteriorPivotEndpoint

/-! An exterior grade-eight or grade-nine pivot would overspend at the actual width-four endpoint. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph RankTenJoint
open ElevenHighThirteen (effective spokes lows)
open ElevenSlack (crossLoss excess)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem no_pivot {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10) (cut : SixSpokesAboveEight G) (hx : x ∈ H) (gx : bareDegree G x=10)
    (h8 : bareContacts G H x = 8) (hy : y ∈ H.filter (Bare G x))
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    False := by
  obtain ⟨_,e,_,ts,four,xt,_,_,keep⟩ := eight_exterior_pivot_endpoint ctx h13 ha hx h8 hy caseY
  have ind := e.independent
  change (e.J∩H).card=4 at four
  have floor : 63≤effective G e.J := effective_floor_at_local_ten ctx.fourFree ctx.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have b := cross_budget ctx h13 ha cut ind
  unfold crossLoss ElevenSlack.excess at b
  have a := single_le_sum (s:=e.J∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,hx⟩)
  obtain ⟨yh,xy⟩ := mem_filter.mp hy
  have yt : y∉e.J := fun h => ind xt h xy.1.ne xy.1
  have r := single_le_sum (s:=H \ e.J) (f:=bareContacts G (e.J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨yh,yt⟩)
  have k := single_le_sum (s:=univ \ e.J) (f:=fun v => bareContacts G e.J v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ y,yt⟩)
  have := ManyHigh.bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (e.J∩H) y≤bareContacts G H y :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=e.J) (H:=H) y
  rcases caseY with h|h|h <;> omega

#print axioms no_pivot
end Erdos151.Order67.TenSlack
