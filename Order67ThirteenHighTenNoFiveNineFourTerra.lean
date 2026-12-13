import Order67ThirteenHighTenFourCap

/-! A (9,4) row with six ordinary lows forces a forbidden (10,5) high. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes effective)
open AtMostFiveHigh (ordinaryContacts)
open ElevenSlack (excess crossLoss)
open scoped Classical

theorem nine_four_many_low_forces_five_ten {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10) (cut : SixSpokesAboveEight G)
    (hNo : ∀ v∈H, bareDegree G v=10 → bareContacts G H v≠5)
    (huH : u∈H) (hu9 : bareDegree G u=9) (hu4 : bareContacts G H u=4) :
    ordinaryContacts G (lows H) u≤5 := by
  by_contra! many
  obtain ⟨T,ti,ts,four,sub⟩ := TenSlack.four_seed ctx hu4 (Or.inr ⟨hu9,many⟩)
  have hRow : (bareRow G u).card=9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hKeep : 9≤bareContacts G T u := by
    have h := card_le_card (show bareRow G u⊆T.filter (Bare G u) from
      fun v hv => mem_filter.mpr ⟨sub hv,(mem_filter.mp hv).2⟩)
    rw [hRow] at h
    exact h
  have huT : u∉T := by
    intro huT
    have hZero : bareContacts G T u=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have zt := (mem_filter.mp hz).1
      have zb := (mem_filter.mp hz).2
      exact ti huT zt zb.1.ne zb.1
    omega
  have floor : 63≤effective G T := effective_floor_at_local_ten ctx.fourFree ctx.no14 ti
    (ordinary_local_of_maximum_independent ti (ts.trans ha.symm)) ts
  have b := TenSlack.cross_budget ctx hH ha cut ti
  unfold ElevenSlack.crossLoss at b
  have r := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH,huT⟩)
  have x := single_le_sum (s:=univ \ T) (f:=fun v => bareContacts G T v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huT⟩)
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have part := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  have hx7 : 7≤ElevenSlack.excess G T := by
    unfold ElevenSlack.excess
    omega
  have hZero (v : Fin 67) (hv : v∈T∩H) : 15-(bareDegree G v+spokes G H v)=0 := by
    have he := single_le_sum (s:=T∩H) (f:=fun v => 15-(bareDegree G v+spokes G H v))
      (fun _ _ => Nat.zero_le _) hv
    omega
  have high (v : Fin 67) (hv : v∈T∩H) : bareDegree G v≤9 := by
    have top := (bare_degree_le_independence_number G v).trans_eq ha
    by_contra! h
    have g : bareDegree G v=10 := by omega
    have hz := hZero v hv
    have hcut := (bare_row_cut (G:=G) (H:=H) v).1
    rw [(bare_row_cut (G:=G) (H:=H) v).2] at hcut
    change bareContacts G H v+spokes G H v=bareDegree G v at hcut
    have hGrade := TenSlack.grade_budget ctx hH ha cut (mem_inter.mp hv).2
    have hn := hNo v (mem_inter.mp hv).2 g
    omega
  have raw := bareDegree_sum_eq_effective_add_excess ti
  change (∑ v∈T,bareDegree G v)=effective G T+ElevenSlack.excess G T at raw
  have upper := ctx.raw_partition_bound T
  have hi := sum_le_sum (s:=T∩H) high
  rw [sum_const,smul_eq_mul,four] at hi
  have sz := card_sdiff_add_card_inter T H
  omega

#print axioms nine_four_many_low_forces_five_ten
end Erdos151.Order67.RankTenJoint
