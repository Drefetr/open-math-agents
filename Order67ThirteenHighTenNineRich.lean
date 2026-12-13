import Order67ThirteenHighTenNineMateSum
import Order67ThirteenHighTenPrivateFlag

/-! A grade-nine row with three high contacts forces a grade-eight anchor with many ordinary lows. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.rich (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (rows : PrivateDegreeRows G H) (dx : bareContacts G H x=3) :
    (∑ v∈J∩H,bareDegree G v)=44 ∧
    31≤(∑ v∈J∩H,ordinaryContacts G (lows H) v) ∧
    ∃ a∈J∩H, bareDegree G a=8 ∧ 7≤ordinaryContacts G (lows H) a := by
  have width := r.width
  have sz := r.size
  have n := card_sdiff_add_card_inter J H
  have part := bareContacts_partition (G:=G) (I:=J) (H:=H) x
  have ub : bareContacts G (J∩H) x≤bareContacts G H x :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have low : bareContacts G (J \ H) x≤(J \ H).card := card_le_card (filter_subset _ _)
  have keep := r.keep
  have full : bareContacts G (J \ H) x=5 := by omega
  have all : (J \ H).filter (Bare G x)=J \ H :=
    eq_of_subset_of_card_le (filter_subset _ _) (show (J \ H).card≤bareContacts G (J \ H) x by omega)
  have mark (v) (hv : v∈J \ H) : ∃ y∈H, G.Adj v y := by
    have m : v∈(J \ H).filter (Bare G x) := by rw [all]; exact hv
    exact ⟨x,r.xh,(mem_filter.mp m).2.1.symm⟩
  have loss := maximum_spoke_loss r.ctx hH (Or.inl r.rank) cut r.ind (r.size.trans r.rank.symm)
  unfold spokeLoss at loss
  have paid := single_le_sum (s:=H \ J) (f:=bareContacts G (J \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨r.xh,r.xj⟩)
  have small := sum_le_sum (s:=J∩H) (fun v _ => (by omega : 7≤ spokes G H v+(7-spokes G H v)))
  rw [sum_const,smul_eq_mul,width,sum_add_distrib] at small
  have ms := r.mate_sum hH mark
  have ord : 31≤∑ v∈J∩H,ordinaryContacts G (lows H) v := by omega
  have floor := retained_grade_cost r.ctx r.rank r.ind r.size r.xj
  have ge : 44≤∑ v∈J∩H,bareDegree G v := by omega
  have bottom := EightExterior.score_at_member (J∩H) _ _ 1
    (fun v _ => r.cap v) (by rw [sum_const,smul_eq_mul,width]; omega)
  have score (a) (am : a∈J∩H) : 2*bareDegree G a+ordinaryContacts G (lows H) a≤24 := by
    have := bottom a am
    have sub : (lows H).filter (Bare G a)⊆univ.filter fun z => Bare G a z ∧ bareDegree G z≤5 :=
      fun z h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,r.ctx.lowGrade z (mem_sdiff.mp (mem_filter.mp h).1).2⟩
    have cap : spokes G H a≤7 := (card_le_card sub).trans (seven_low_spokes r.ctx.fourFree r.ctx.no14 a)
    have := bare_row_cut (G:=G) (H:=H) a
    exact (rows a (mem_inter.mp am).2 (by omega)).1
  have total := sum_le_sum score
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,width] at total
  refine ⟨by omega,ord,?_⟩
  by_contra! none
  have pt (a) (am : a∈J∩H) : ordinaryContacts G (lows H) a≤6 := by
    have := score a am
    have := bottom a am
    have := none a am
    omega
  have top := sum_le_sum pt
  rw [sum_const,smul_eq_mul,width] at top
  omega

#print axioms NineRow.rich
end Erdos151.Order67.TenSlack
