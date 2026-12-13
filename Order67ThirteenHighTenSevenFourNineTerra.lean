import Order67ThirteenHighTenFourCap

/-! Four-contact grade-nine pivots are excluded at a seven-high centre. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {u : Fin 67}

theorem seven_pivot_four_nine_impossible {x : Fin 67} (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (gx : bareDegree G x=10) (dx : bareContacts G H x=7)
    (uh : u∈H) (xu : Bare G x u) (du : bareContacts G H u=4)
    (caseU : bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u) : False := by
  obtain ⟨T,ti,ts,four,sub⟩ := four_seed c du (Or.inr caseU)
  have xt := sub (mem_filter.mpr ⟨mem_univ x,bare_symm xu⟩)
  have ut : u∉T := fun h => ti xt h xu.1.ne xu.1
  have keep : 9≤bareContacts G T u := by
    have ac := TwelveHighUpper.bare_row_card u (G:=G)
    have le : (bareRow G u).card≤bareContacts G T u := card_le_card
      fun v hv => mem_filter.mpr ⟨sub hv,(mem_filter.mp hv).2⟩
    omega
  have a := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,ut⟩)
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ti
    (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have b := cross_budget c hH ha cut ti
  unfold ElevenSlack.crossLoss ElevenSlack.excess at b
  have r := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨xt,xh⟩)
  have q := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨uh,ut⟩)
  have := bare_row_cut (G:=G) (H:=H) x
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  omega

#print axioms seven_pivot_four_nine_impossible
end Erdos151.Order67.TenSlack
