import Order67ThirteenHighTenFourCap

/-! A rich four-contact pivot forces a grade-ten high with five high contacts. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes effective)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem four_contact_rich_forces_five_ten {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10) (cut : SixSpokesAboveEight G)
    (hNo : ∀ v∈H, bareDegree G v=10 → bareContacts G H v≠5)
    (huH : u∈H) (hu4 : bareContacts G H u=4)
    (hCase : (bareDegree G u=8 ∧ 7≤ordinaryContacts G (lows H) u) ∨
      (bareDegree G u=9 ∧ 6≤ordinaryContacts G (lows H) u)) : False := by
  obtain ⟨T,ti,ts,four,sub⟩ := TenSlack.four_seed ctx hu4 hCase
  have hg : 8≤bareDegree G u ∧ bareDegree G u≤9 := by rcases hCase with h|h <;> omega
  have hRow : (bareRow G u).card=bareDegree G u := TwelveHighUpper.bare_row_card u
  have hKeep : bareDegree G u≤bareContacts G T u := by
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
  have budget := TenSlack.cross_budget ctx hH ha cut ti
  unfold ElevenSlack.crossLoss at budget
  have low := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH,huT⟩)
  have root := single_le_sum (s:=univ \ T) (f:=fun v => bareContacts G T v-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huT⟩)
  have hx : bareDegree G u-2≤ElevenSlack.excess G T := by unfold ElevenSlack.excess; omega
  have mono : bareContacts G (T∩H) u≤bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have part := bareContacts_partition (G:=G) (I:=T) (H:=H) u
  let K := T∩H
  let Ten := K.filter fun v => bareDegree G v=10
  let loss := fun v => 15-(bareDegree G v+spokes G H v)
  have hTenSub : Ten⊆K := filter_subset _ _
  have hOne (v : Fin 67) (hv : v∈Ten) : 1≤loss v := by
    obtain ⟨hvK,gv⟩ := mem_filter.mp hv
    have vH := (mem_inter.mp hvK).2
    have d5 := grade_ten_needs_five_high_bare_contacts ctx ha gv
    have no := hNo v vH gv
    have split := (bare_row_cut (G:=G) (H:=H) v).1
    rw [(bare_row_cut (G:=G) (H:=H) v).2] at split
    change bareContacts G H v+spokes G H v=bareDegree G v at split
    dsimp [loss]
    omega
  have hTenLe := sum_le_sum (s:=Ten) hOne
  rw [sum_const,smul_eq_mul,mul_one] at hTenLe
  have hLossSub := sum_le_sum_of_subset_of_nonneg (f:=loss) hTenSub (fun _ _ _ => Nat.zero_le _)
  have hLoss : (∑ v∈K,loss v)+2*bareDegree G u≤18 := by
    dsimp [K,loss]
    omega
  have hCount : Ten.card+2*bareDegree G u≤18 := by omega
  have raw := bareDegree_sum_eq_effective_add_excess ti
  change (∑ v∈T,bareDegree G v)=effective G T+ElevenSlack.excess G T at raw
  have upper := ctx.raw_partition_bound T
  have sz := card_sdiff_add_card_inter T H
  have hHighLower : bareDegree G u+31≤∑ v∈K,bareDegree G v := by
    dsimp [K]
    omega
  have hHighUpper : (∑ v∈K,bareDegree G v)≤36+Ten.card := by
    have point (v : Fin 67) (_ : v∈K) : bareDegree G v≤9+(if bareDegree G v=10 then 1 else 0) := by
      have top := (bare_degree_le_independence_number G v).trans_eq ha
      split_ifs <;> omega
    have hs := sum_le_sum point
    simp only [sum_add_distrib] at hs
    rw [sum_const,smul_eq_mul,four] at hs
    have flag : (∑ v∈K,if bareDegree G v=10 then 1 else 0)=Ten.card := by
      dsimp [Ten]
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [flag] at hs
    omega
  omega

#print axioms four_contact_rich_forces_five_ten
end Erdos151.Order67.RankTenJoint
