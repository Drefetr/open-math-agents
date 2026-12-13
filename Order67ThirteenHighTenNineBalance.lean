import Order67ThirteenHighTenNineSlotSum
import Order67ThirteenHighTenNineSparse

/-! Tight ordinary coverage and at most one lost ordered high pair. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x : Fin 67}

theorem NineRow.balance (r : NineRow G H J x) (hH : H.card=13) (cut : SixSpokesAboveEight G)
    (rows : PrivateDegreeRows G H) (dx : bareContacts G H x=3) :
    (∑ a∈J∩H,ordinaryContacts G (lows H) a)=32 ∧
    (∑ a∈J∩H,slotLoss G H J a)≤1 ∧
    (∀ a∈J∩H, 2*bareDegree G a+ordinaryContacts G (lows H) a=24) := by
  obtain ⟨score,_,_⟩ := r.rich hH cut rows dx
  obtain ⟨mark,sp⟩ := r.mark_spokes hH cut dx
  have w := r.width
  have bottom := EightExterior.score_at_member (J∩H) _ _ 1
    (fun v _ => r.cap v) (by rw [sum_const,smul_eq_mul,w,score])
  have pt (a) (am : a∈J∩H) : 2*bareDegree G a+ordinaryContacts G (lows H) a≤24 := by
    have := bottom a am
    have sub : (lows H).filter (Bare G a)⊆univ.filter fun z => Bare G a z ∧ bareDegree G z≤5 :=
      fun z h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,r.ctx.lowGrade z (mem_sdiff.mp (mem_filter.mp h).1).2⟩
    have cap : spokes G H a≤7 := (card_le_card sub).trans (seven_low_spokes r.ctx.fourFree r.ctx.no14 a)
    have := bare_row_cut (G:=G) (H:=H) a
    exact (rows a (mem_inter.mp am).2 (by omega)).1
  have total := sum_le_sum pt
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,w,score] at total
  have bound := r.slot_sum hH mark score
  have loc := ordinary_local_of_maximum_independent r.ind (r.size.trans r.rank.symm)
  have slack := general_slack r.ctx hH loc r.size r.width mark
    (nine_three_no_private r.ctx r.rank r.cap r.xh r.xj r.keep r.ind r.size r.width)
  have m := sum_le_sum (s:=J \ H) (fun i hi => r.low_mate_bound hi)
  rw [←mul_sum] at m
  have few : (∑ a∈J∩H,slotLoss G H J a)≤5 := by omega
  have better := sum_le_sum (s:=J \ H) (fun i hi => r.mate_sparse hi few)
  rw [←mul_sum] at better
  refine ⟨by omega,by omega,?_⟩
  have exactRows := EightExterior.score_at_member (J∩H) _ _ 0 pt (by
    rw [sum_const,smul_eq_mul,w,sum_add_distrib,←mul_sum,score]
    omega)
  intro a aj
  exact le_antisymm (pt a aj) (by simpa using exactRows a aj)

#print axioms NineRow.balance
end Erdos151.Order67.TenSlack
