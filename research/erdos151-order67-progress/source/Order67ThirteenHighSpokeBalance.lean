import Order67ThirteenHighTenCrossBudget

/-! A common bound on missing low spokes at both residual ranks. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ElevenSlack (crossLoss excess)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)}

noncomputable def spokeLoss (G : Graph) (H J : Finset (Fin 67)) :=
  (∑ v∈J∩H, (7-spokes G H v))+
  (∑ v∈J \ H, (5-bareDegree G v))+
  (∑ v∈H \ J, (2-bareContacts G J v))+
  (∑ v∈H \ J, bareContacts G (J \ H) v)

theorem spoke_balance (c : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) (cut : SixSpokesAboveEight G)
    (ind : G.IsIndepSet J) :
    effective G J+spokeLoss G H J≤5*J.card+26 := by
  have cross : 2*effective G J+excess G J+crossLoss G H J≤10*J.card+3*(J∩H).card+26 :=
    ha.elim (fun h => cross_budget c hH h cut ind) (fun h => ElevenSlack.cross_budget c hH h cut ind)
  have hi (v) (hv : v∈J∩H) :
      8+(7-spokes G H v)≤bareDegree G v+(15-(bareDegree G v+spokes G H v)) := by
    have sub : (ElevenHighThirteen.lows H).filter (Bare G v) ⊆ univ.filter fun y => Bare G v y ∧ bareDegree G y≤5 :=
      fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,c.lowGrade y (mem_sdiff.mp (mem_filter.mp hy).1).2⟩
    have cap : spokes G H v≤7 := (card_le_card sub).trans (seven_low_spokes c.fourFree c.no14 v)
    omega
  have h := sum_le_sum hi
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at h
  have low (v) (hv : v∈J \ H) : bareDegree G v+(5-bareDegree G v)=5 := by
    have := c.lowGrade v (mem_sdiff.mp hv).2
    omega
  have l := sum_congr rfl low
  rw [sum_add_distrib,sum_const,smul_eq_mul] at l
  have part := card_sdiff_add_card_inter J H
  have split := sum_sdiff (f:=bareDegree G) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left] at split
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ v∈J,bareDegree G v)=effective G J+excess G J at raw
  unfold spokeLoss
  unfold crossLoss at cross
  omega

theorem maximum_spoke_loss (c : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) (cut : SixSpokesAboveEight G)
    (ind : G.IsIndepSet J) (size : J.card=G.indepNum) :
    spokeLoss G H J+6*J.card≤73 := by
  have a := spoke_balance c hH ha cut ind
  have loc := ordinary_local_of_maximum_independent ind size
  rcases ha with ten|eleven
  · have floor : 63≤effective G J := effective_floor_at_local_ten c.fourFree c.no14 ind loc (size.trans ten)
    omega
  · have floor : 74≤effective G J := effective_floor_at_local_eleven c.fourFree c.no14 ind loc (size.trans eleven)
    omega

#print axioms spoke_balance
#print axioms maximum_spoke_loss
end Erdos151.Order67.TenSlack
