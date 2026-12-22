import Order67ThirteenHighTenSevenFiveWeightRowTerra
import Order67ThirteenHighTenSevenLargePenaltyTerra
import Order67ThirteenHighTenSevenFourNineTerra
import Order67ThirteenHighTenFiveMate
import Order67ThirteenHighTenSevenExcessTenTerra
import Order67ThirteenHighTenSevenNoPivotTerra
import Order67ThirteenHighTenSevenNeighbourContactsExactTerra

/-! Seven-contact grade-ten pivots have at most nine high-column excess. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open scoped Classical

theorem seven_pivot_high_excess_le_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=7 →
      bareHighExcess G H (bareRow G x)≤9 := by
  intro H x hx10 hx7
  let P := H.filter (Bare G x)
  let E := bareHighExcess G H (bareRow G x)
  let s := fun y => 5*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y)
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hHigh (y : Fin 67) (hy : y∈H) : 6≤bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=7 := hx7
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have hWeight := (seven_high_neighbourhood_weights ctx hH ha hHigh hx10 hx7 5
    (fun y => 5*(bareDegree G y-5)+G.degree y) s (fun _ _ => Nat.le_add_right _ _)
    (fun _ _ => by dsimp [s]; omega)).2.2
  change 5*(16+E)+46≤∑ y∈P,s y at hWeight
  let Large := P.filter fun y => 4≤bareContacts G H y
  have hRow (y : Fin 67) (hy : y∈P) :
      s y+(if 4≤bareContacts G H y then 2 else 0)≤19+2*bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    have hyH := (mem_filter.mp hy).1
    have hp : 1≤bareContacts G H y := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hb⟩⟩
    have hNo : ¬(bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7) := by
      intro hh
      exact TenSlack.seven_pivot_forbidden_nine_starts ctx hH ha cut hxH hx10 hx7 hy (Or.inr hh)
    have hBase := rank_ten_high_five_weight_row ctx hH ha cut hHigh hyH hp hNo
    by_cases hd : 4≤bareContacts G H y
    · have hNo49 : ¬(bareContacts G H y=4 ∧ bareDegree G y=9 ∧ 6≤ordinaryContacts G (lows H) y-purity G y) := by
        intro hh
        exact TenSlack.seven_pivot_four_nine_impossible ctx hH ha cut hxH hx10 hx7 hyH hb hh.1 ⟨hh.2.1,by omega⟩
      have hNo510 : ¬(bareContacts G H y=5 ∧ bareDegree G y=10) := by
        intro hh
        have hm := TenSlack.rank_ten_original_five_mate hG hc hn ha y hh.2 hh.1 x (RankTwelveCrossing.flipBare hb) hx10
        change bareContacts G H x≤6 at hm
        omega
      have hStrong := rank_ten_high_five_weight_large_penalty ctx hH ha cut hHigh hyH hd hNo49 hNo510
      simp only [if_pos hd]
      exact hStrong
    · simp only [if_neg hd,add_zero]
      exact hBase
  have hUpper := sum_le_sum hRow
  simp only [sum_add_distrib] at hUpper
  have hFlag : (∑ y∈P,if 4≤bareContacts G H y then 2 else 0)=2*Large.card := by
    change (∑ y∈P,if 4≤bareContacts G H y then 2 else 0)=2*(P.filter fun y => 4≤bareContacts G H y).card
    rw [←sum_filter,sum_const,smul_eq_mul]
    omega
  rw [hFlag] at hUpper
  rw [sum_const,smul_eq_mul,hPc,←mul_sum] at hUpper
  have hBudget := (rank_ten_original_seven_neighbours_exact_contact_bound hG hc hn ha x hx10 hx7).2.1
  change (∑ y∈P,bareContacts G H y)≤12+E at hBudget
  have hE10 := seven_pivot_high_excess_le_ten hG hc hn ha x hx10 hx7
  change E≤10 at hE10
  by_contra! hBad
  have hLarge : Large.card=0 := by omega
  have hSmall (y : Fin 67) (hy : y∈P) : bareContacts G H y≤3 := by
    by_contra! hh
    have : y∈Large := mem_filter.mpr ⟨hy,hh⟩
    have hc := card_pos.mpr ⟨y,this⟩
    omega
  have hSum := sum_le_sum (s:=P) hSmall
  rw [sum_const,smul_eq_mul,hPc] at hSum
  omega

#print axioms seven_pivot_high_excess_le_nine
end Erdos151.Order67.RankTenJoint
