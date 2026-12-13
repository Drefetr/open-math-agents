import Order67ThirteenHighTenNineRich
import Order67ThirteenHighTenNoFiveFourPivotTerra

/-! A rich grade-eight anchor at the retained ten has one, three or five high contacts. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a : Fin 67}

theorem rich_two_impossible (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (cap : ∀ v,bareDegree G v≤9) (ah : a∈H) (ga : bareDegree G a=8)
    (da : bareContacts G H a=2) (ua : 7≤ordinaryContacts G (lows H) a) : False := by
  have no : ¬PureAt G a := by
    intro h
    rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes h] at ua
    have := bare_row_cut (G:=G) (H:=H) a
    omega
  have zero : purity G a=0 := by simp [purity,no]
  obtain ⟨I,hi,h9,h2,sub,adj⟩ := exterior_nine_start (G:=G) (H:=H) (y:=a)
    (Or.inr (Or.inl ⟨da,ga,by omega⟩))
  obtain ⟨e,_,w,_,sum⟩ := at_most_two_contact_nine_start_terminal ctx ha ah (by omega) hi h9 h2 sub adj
  have small := sum_le_sum (s:=e.J∩H) (fun v _ => cap v)
  rw [sum_const,smul_eq_mul,show (e.J∩H).card=4 from w] at small
  omega

theorem NineRow.odd (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (rows : PrivateDegreeRows G H) (dx : bareContacts G H x=3) :
    ∃ a∈J∩H, bareDegree G a=8 ∧ 7≤ordinaryContacts G (lows H) a ∧
      (bareContacts G H a=1 ∨ bareContacts G H a=3 ∨ bareContacts G H a=5) ∧
      (∀ v∈(J∩H).erase a,bareDegree G v=9) := by
  obtain ⟨score,_,a,aj,ga,ua⟩ := r.rich hH cut rows dx
  have ah := (mem_inter.mp aj).2
  let T := (J∩H).erase a
  have size : T.card=4 := by unfold T; rw [card_erase_of_mem aj,r.width]
  have sum : (∑ v∈T,bareDegree G v)+bareDegree G a=∑ v∈J∩H,bareDegree G v :=
    sum_erase_add _ _ aj
  have bound := EightExterior.score_at_member T _ _ 0 (fun v _ => r.cap v)
    (by rw [sum_const,smul_eq_mul,size]; omega)
  have nine (v) (hv : v∈T) : bareDegree G v=9 := Nat.le_antisymm (r.cap v) (by simpa using bound v hv)
  have each (v) (hv : v∈T) : 1≤7-spokes G H v := by
    have := grade_budget r.ctx hH r.rank cut (mem_inter.mp (mem_erase.mp hv).2).2
    have := nine v hv
    omega
  have s := sum_le_sum each
  rw [sum_const,smul_eq_mul,size] at s
  have loss := maximum_spoke_loss r.ctx hH (Or.inl r.rank) cut r.ind (r.size.trans r.rank.symm)
  unfold spokeLoss at loss
  have part := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  have ub : bareContacts G (J∩H) x≤bareContacts G H x :=
    card_le_card (fun _ h => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have mark := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨r.xh,r.xj⟩)
  have rem : (∑ v∈T,(7-spokes G H v))+(7-spokes G H a)=∑ v∈J∩H,(7-spokes G H v) :=
    sum_erase_add _ (fun v => 7-spokes G H v) aj
  have keep := r.keep
  have js := r.size
  have sub : (lows H).filter (Bare G a)⊆univ.filter fun z => Bare G a z ∧ bareDegree G z≤5 :=
    fun z h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,r.ctx.lowGrade z (mem_sdiff.mp (mem_filter.mp h).1).2⟩
  have low : spokes G H a≤7 := (card_le_card sub).trans (seven_low_spokes r.ctx.fourFree r.ctx.no14 a)
  have := bare_row_cut (G:=G) (H:=H) a
  have two : bareContacts G H a≠2 := fun h => rich_two_impossible r.ctx r.rank r.cap ah ga h ua
  have four : bareContacts G H a≠4 := fun h =>
    four_contact_rich_forces_five_ten r.ctx hH r.rank cut (fun v _ g => by have := r.cap v; omega)
      ah h (Or.inl ⟨ga,ua⟩)
  exact ⟨a,aj,ga,ua,by omega,nine⟩

#print axioms rich_two_impossible
#print axioms NineRow.odd
end Erdos151.Order67.TenSlack
