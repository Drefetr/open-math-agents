import Order67ThirteenHighTenSevenTwoWeightRowTerra
import Order67ThirteenHighTenSevenNoPivotTerra
import Order67ThirteenHighTenSevenFourNineTerra
import Order67ThirteenHighTenFiveMate
import Order67ThirteenHighTenSevenNeighbourContactsExactTerra

/-! Seven-contact grade-ten pivots have at most eight high-column excess. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open scoped Classical

theorem seven_pivot_high_excess_le_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=7 →
      bareHighExcess G H (bareRow G x)≤8 := by
  intro H x hx10 hx7
  let P := H.filter (Bare G x)
  let E := bareHighExcess G H (bareRow G x)
  let l := fun y => ordinaryContacts G (lows H) y-purity G y
  let s7 := fun y => 7*(bareDegree G y-5)+l y
  let s := fun y => 7*(bareDegree G y-5)+2*l y
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hHigh (y : Fin 67) (hy : y∈H) : 6≤bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=7 := hx7
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have w7 := (seven_high_neighbourhood_weights ctx hH ha hHigh hx10 hx7 7
    (fun y => 7*(bareDegree G y-5)+G.degree y) s7 (fun _ _ => Nat.le_add_right _ _)
    (fun _ _ => by dsimp [s7,l]; omega)).2.2
  change 7*(16+E)+46≤∑ y∈P,s7 y at w7
  have w0 := (seven_high_neighbourhood_weights ctx hH ha hHigh hx10 hx7 0
    (fun y => G.degree y) l (fun _ _ => by simp)
    (fun _ _ => by dsimp [l]; omega)).2.2
  simp only [zero_mul,zero_add] at w0
  change 46≤∑ y∈P,l y at w0
  have hSum : (∑ y∈P,s y)=(∑ y∈P,s7 y)+(∑ y∈P,l y) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    dsimp [s,s7]
    omega
  have hWeight : 7*(16+E)+92≤∑ y∈P,s y := by rw [hSum]; omega
  have hRow (y : Fin 67) (hy : y∈P) : s y≤35+bareContacts G H y := by
    have hb := (mem_filter.mp hy).2
    have hyH := (mem_filter.mp hy).1
    have hp : 1≤bareContacts G H y := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hb⟩⟩
    have hNo : ¬(bareContacts G H y=1 ∧ bareDegree G y=8 ∧ l y=7) := by
      intro hh
      exact TenSlack.seven_pivot_forbidden_nine_starts ctx hH ha cut hxH hx10 hx7 hy (Or.inr hh)
    have hNo49 : ¬(bareContacts G H y=4 ∧ bareDegree G y=9 ∧ 6≤l y) := by
      intro hh
      exact TenSlack.seven_pivot_four_nine_impossible ctx hH ha cut hxH hx10 hx7 hyH hb hh.1 ⟨hh.2.1,by dsimp [l] at hh; omega⟩
    have hNo510 : ¬(bareContacts G H y=5 ∧ bareDegree G y=10) := by
      intro hh
      have hm := TenSlack.rank_ten_original_five_mate hG hc hn ha y hh.2 hh.1 x (RankTwelveCrossing.flipBare hb) hx10
      change bareContacts G H x≤6 at hm
      omega
    exact rank_ten_high_seven_two_weight_row ctx hH ha cut hHigh hyH hp hNo hNo49 hNo510
  have hUpper := sum_le_sum hRow
  have hRhs : (∑ y∈P,(35+bareContacts G H y))=35*7+∑ y∈P,bareContacts G H y := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hPc]
  rw [hRhs] at hUpper
  have hBudget := (rank_ten_original_seven_neighbours_exact_contact_bound hG hc hn ha x hx10 hx7).2.1
  change (∑ y∈P,bareContacts G H y)≤12+E at hBudget
  change E≤8
  omega

#print axioms seven_pivot_high_excess_le_eight
end Erdos151.Order67.RankTenJoint
