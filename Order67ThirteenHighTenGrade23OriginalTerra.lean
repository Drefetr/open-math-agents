import Order67ThirteenHighTenGrade24RowsOriginalTerra
import Order67ThirteenHighTenSevenRowCap
import Order67ThirteenHighTenNoPivot

/-! The actual nine-start pivot excludes a grade-sum of 24. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem eight_pivot_grade_sum_le_twenty_three {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    bareHighExcess G H (bareRow G x)≤9 →
      (∑ y∈P,(bareDegree G y-5))≤23 := by
  intro H x hx10 hx8 P hE
  by_contra! hB
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x∈H := by by_contra hh; have := hLow x hh; omega
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have hSeven : ∀ u∈P, bareContacts G H u=2 → bareDegree G u=7 →
      8≤ordinaryContacts G (lows H) u-purity G u →
      (∑ v∈P,(bareContacts G H v-3))≤1 := by
    intro u hu hd hg hl
    have hLow8 : 8≤ordinaryContacts G (lows H) u := by omega
    exact TenSlack.seven_row_cap hG hc hn ha x hx10 hx8 u hu hd hg hLow8
  obtain ⟨_,_,_,_,y,hy,hy8,hCase⟩ := eight_pivot_grade24_rows hG hc hn ha x hx10 hx8 hB hE hSeven
  apply TenSlack.no_pivot ctx hH ha cut hxH hx10 hx8 hy
  rcases hCase with h|h
  · exact Or.inr (Or.inl ⟨h.1,hy8,h.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,hy8,h.2⟩)

#print axioms eight_pivot_grade_sum_le_twenty_three
end Erdos151.Order67.RankTenJoint
