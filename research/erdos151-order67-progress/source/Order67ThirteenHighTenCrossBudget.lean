import Order67ThirteenHighElevenCrossBudget
import Order67ThirteenHighTenGradeTenHighGradeSumTerra

/-! The incidence budget at rank ten with the same row losses as at rank eleven. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bare_row_cut)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

theorem grade_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) {x} (hx : x∈H) :
    bareDegree G x+spokes G H x≤15 := by
  have cap := (bare_degree_le_independence_number G x).trans_eq ha
  have sub : (lows H).filter (Bare G x) ⊆ univ.filter fun y => Bare G x y ∧ bareDegree G y≤5 :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,c.lowGrade y (mem_sdiff.mp (mem_filter.mp hy).1).2⟩
  by_cases b : bareDegree G x=10
  · have lb := RankTenJoint.grade_ten_bare_high_grade_sum c ha b
    have hi := sum_le_sum (s:=H.filter (Bare G x)) (fun y _ => (bare_degree_le_independence_number G y).trans_eq ha)
    rw [sum_const,smul_eq_mul] at hi
    change (bareContacts G H x)*10≥∑ y∈H.filter (Bare G x),bareDegree G y at hi
    have := bare_row_cut (G:=G) (H:=H) x
    omega
  by_cases g : 9≤bareDegree G x
  · have t : spokes G H x≤6 := (card_le_card sub).trans (cut x g)
    omega
  have t : spokes G H x≤7 := (card_le_card sub).trans (seven_low_spokes c.fourFree c.no14 x)
  omega

theorem capacity (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) :
    let I := J∩H
    let X := ∑ y∈univ \ J, (bareContacts G J y-2)
    let Y := ∑ y∈H \ J, (bareContacts G I y-2)
    2*effective G J+2*X+2*(∑ y∈J \ H, (5-bareDegree G y))+
      (∑ x∈I, (15-(bareDegree G x+spokes G H x)))+
      (∑ y∈H \ J, (2-bareContacts G I y)) =
      10*J.card+3*I.card+26+Y := by
  intro I X Y
  have pt (x) (hx : x∈I) :
      2*bareDegree G x+(15-(bareDegree G x+spokes G H x)) = 15+bareContacts G H x := by
    have := grade_budget c hH ha cut (mem_inter.mp hx).2
    have := bare_row_cut (G:=G) (H:=H) x
    omega
  have hi := sum_congr rfl pt
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hi
  have lr (x) (hx : x∈J \ H) : bareDegree G x+(5-bareDegree G x)=5 := by
    have := c.lowGrade x (mem_sdiff.mp hx).2
    omega
  have lo := sum_congr rfl lr
  rw [sum_add_distrib,sum_const,smul_eq_mul] at lo
  have eq (x) (hx : x∈I) : bareContacts G H x=bareContacts G (H \ J) x := by
    unfold bareContacts
    congr 1
    ext y
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,fun hy => ind (mem_inter.mp hx).1 hy h.2.1.ne h.2.1⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl eq,sum_bareContacts_comm] at hi
  have col (y) (_ : y∈H \ J) : bareContacts G I y+(2-bareContacts G I y)=2+(bareContacts G I y-2) := by omega
  have co := sum_congr rfl col
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at co
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ y∈J,bareDegree G y)=effective G J+X at raw
  have split := sum_sdiff (f:=bareDegree G) (show I⊆J from inter_subset_left)
  dsimp only [I] at split
  rw [sdiff_inter_self_left] at split
  have l := card_sdiff_add_card_inter J H
  have r := card_sdiff_add_card_inter H J
  rw [inter_comm] at r
  unfold Y
  dsimp only [I] at *
  omega

#print axioms grade_budget
#print axioms capacity

open ElevenSlack (excess crossLoss)
theorem cross_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) :
    2*effective G J+excess G J+crossLoss G H J≤10*J.card+3*(J∩H).card+26 := by
  have b := capacity c hH ha cut ind
  dsimp only at b
  have col (y) (_ : y∈H \ J) :
      2-bareContacts G J y+bareContacts G (J \ H) y+(bareContacts G (J∩H) y-2)=
      2-bareContacts G (J∩H) y+(bareContacts G J y-2) := by
    have := bareContacts_partition (G:=G) (I:=J) (H:=H) y
    omega
  have t := sum_congr rfl col
  simp only [sum_add_distrib] at t
  have sub : H \ J ⊆ univ \ J := fun y hy => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  have := sum_le_sum_of_subset (f:=fun y => bareContacts G J y-2) sub
  unfold excess crossLoss
  omega


#print axioms cross_budget
end Erdos151.Order67.TenSlack
