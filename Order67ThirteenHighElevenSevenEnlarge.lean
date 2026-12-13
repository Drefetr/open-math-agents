import Order67ThirteenHighElevenSevenMissed
import Order67NineAnchorVerifiedFloor

/-! An independent nine-set containing seven low spokes must exchange one of them for two highs. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem seven_enlarge (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=9) (hx : x∈H)
    (seven : 7≤bareContacts G (J \ H) x) :
    (J∩H).card=2 ∧ ∃ T : Finset (Fin 67), G.IsIndepSet T ∧ OrdinaryEnlargementStep G J T ∧
      OrdinaryLocal G T ∧ T.card=10 ∧ (T∩H).card=4 ∧ bareContacts G (T \ H) x=6 ∧
      excess G T+crossLoss G H T≤12 := by
  have part := card_sdiff_add_card_inter J H
  have l : bareContacts G (J \ H) x≤(J \ H).card := card_le_card (filter_subset _ _)
  have xj : x∉J := by
    intro xin
    have z : bareContacts G (J \ H) x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨h,b⟩ := mem_filter.mp hy
      exact ind xin (mem_sdiff.mp h).1 b.1.ne b.1
    omega
  have non : ¬ OrdinaryLocal G J := by
    intro loc
    have floor : 52≤effective G J := effective_floor_at_local_nine c.fourFree c.no14 ind loc size
    have hi := sum_le_sum (s:=J∩H) (fun y hy =>
      rank_eleven_high_bare_degree_le_ten_round4 c hH ha (mem_inter.mp hy).2)
    rw [sum_const,smul_eq_mul] at hi
    have upper := c.raw_partition_bound J
    have raw := bareDegree_sum_eq_effective_add_excess ind
    change (∑ y∈J,bareDegree G y)=effective G J+∑ y∈univ \ J,(bareContacts G J y-2) at raw
    have a := single_le_sum (s:=univ \ J) (f:=fun y => bareContacts G J y-2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,xj⟩)
    have := bareContacts_partition (G:=G) (I:=J) (H:=H) x
    omega
  obtain ⟨T,ti,st⟩ := exists_ordinary_enlargement_step ind non
  have ts : T.card=10 := by rw [st.size,size]
  let L := (J \ H).filter (Bare G x)
  have sub : L⊆J := (filter_subset _ _).trans sdiff_subset
  have lost := (card_le_card (sdiff_subset_sdiff_left T sub)).trans st.lost
  have split := card_sdiff_add_card_inter L T
  have keep : (L∩T).card≤bareContacts G (T \ H) x := by
    apply card_le_card
    intro y hy
    obtain ⟨yl,yt⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨yt,(mem_sdiff.mp (mem_filter.mp yl).1).2⟩,(mem_filter.mp yl).2⟩
  have count : 7≤L.card := seven
  have cap := ten_low_cap c hH ha cut ti ts hx
  have six : bareContacts G (T \ H) x=6 := by omega
  have loc := cap.2 six.ge
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ti loc ts
  have col := cross_budget c hH ha cut ti
  have width := AtMostFiveHigh.step_high_bound (H:=H) st
  have z : bareContacts G (T \ H) x≤(T \ H).card := card_le_card (filter_subset _ _)
  have tc := card_sdiff_add_card_inter T H
  have ct := bareContacts_partition (G:=G) (I:=T) (H:=H) x
  have xt : x∉T := by
    intro h
    have zt : bareContacts G T x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ty,b⟩ := mem_filter.mp hy
      exact ti h ty b.1.ne b.1
    omega
  have a := single_le_sum (s:=univ \ T) (f:=fun y => bareContacts G T y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,xt⟩)
  have b := single_le_sum (s:=H \ T) (f:=bareContacts G (T \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hx,xt⟩)
  have four : (T∩H).card=4 := by
    unfold excess crossLoss at col
    omega
  exact ⟨by omega,T,ti,st,loc,ts,four,six,by omega⟩

#print axioms seven_enlarge
end Erdos151.Order67.ElevenSlack
