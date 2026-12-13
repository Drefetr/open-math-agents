import Order67ThirteenHighTenCrossBudget
import Order67ThirteenHighTenExteriorPivotEndpoint

/-! An exterior grade-eight or grade-nine pivot would overspend at the actual width-four endpoint. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph RankTenJoint
open ManyHigh (bareRow)
open ElevenHighThirteen (effective spokes lows)
open ElevenSlack (crossLoss excess)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem seven_pivot_forbidden_nine_starts {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10) (cut : SixSpokesAboveEight G) (hx : x ∈ H) (gx : bareDegree G x=10)
    (h8 : bareContacts G H x = 7) (hy : y ∈ H.filter (Bare G x))
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    False := by
  have case0 : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7) :=
    caseY.elim Or.inl (fun h => Or.inr (Or.inr h))
  obtain ⟨I,hI,h9,h2,hRow,hAdj⟩ := exterior_nine_start case0
  have h7 : 7≤bareDegree G y := by rcases caseY with h|h <;> omega
  obtain ⟨e,ts,four,hret,_⟩ := at_most_two_contact_nine_start_terminal ctx ha (mem_filter.mp hy).1 h7 hI h9 h2 hRow hAdj
  have xt : x∈e.J := hret (mem_inter.mpr ⟨hRow (mem_filter.mpr
    ⟨mem_univ _,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩),hx⟩)
  have keep0 := e.retains_contacts (bareRow G y) hRow
  have eq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,eq] at keep0
  change bareDegree G y≤bareContacts G e.J y+e.steps at keep0
  have size := e.size
  have keep : bareDegree G y≤bareContacts G e.J y+1 := by omega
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
  rcases caseY with h|h <;> omega

#print axioms seven_pivot_forbidden_nine_starts
end Erdos151.Order67.TenSlack
