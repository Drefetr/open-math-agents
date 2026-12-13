import Order67ThirteenHighTenSevenExchange
import Order67ThirteenHighTenSevenNarrow

/-! A thin grade-seven pivot leaves at most one high contact above three in the entire row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem seven_row_cap {G : Graph} (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    ∀ u∈P, bareContacts G H u=2 → bareDegree G u=7 → 8≤ordinaryContacts G (lows H) u →
      (∑ v∈P,(bareContacts G H v-3))≤1 := by
  intro H x gx dx P u hu hd hg hl
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨uh,up⟩ := mem_filter.mp hu
  obtain ⟨T,ti,ts,four,sub,keep⟩ := seven_exchange c ha hd hg hl
  have xt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,bare_symm up⟩,xh⟩)
  have ut : u∉T := fun h => ti xt h up.1.ne up.1
  exact column_sum hH ti four xt dx up uh hd keep (narrow c hH ha cut ti ts four xh xt gx dx uh ut hd keep)

#print axioms seven_row_cap
end Erdos151.Order67.TenSlack
