import Order67ThirteenHighElevenSlackConsequences

/-! All high columns charged simultaneously, including their contacts to selected lows. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

noncomputable def crossLoss (G : Graph) (H J : Finset (Fin 67)) :=
  2*(∑ y∈J \ H, (5-bareDegree G y))+
    (∑ x∈J∩H, (15-(bareDegree G x+spokes G H x)))+
    (∑ y∈H \ J, (2-bareContacts G J y))+
    (∑ y∈H \ J, bareContacts G (J \ H) y)

theorem cross_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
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

theorem maximum_cross_budget (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet J) (size : J.card=11) :
    12+excess G J+crossLoss G H J≤3*(J∩H).card := by
  have loc := ordinary_local_of_maximum_independent ind (size.trans ha.symm)
  have floor : 74≤effective G J := effective_floor_at_local_eleven c.fourFree c.no14 ind loc size
  have := cross_budget c hH ha cut ind
  omega

#print axioms cross_budget
#print axioms maximum_cross_budget
end Erdos151.Order67.ElevenSlack
