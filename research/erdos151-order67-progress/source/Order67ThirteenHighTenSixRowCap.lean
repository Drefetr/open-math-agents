import Order67ThirteenHighTenSixExchange
import Order67ThirteenHighTenSixColumns

/-! A thin grade-six pivot leaves at most two high contacts above three in the entire row. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem six_row_cap {G : Graph} (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    ∀ u∈P, bareContacts G H u=2 → bareDegree G u=6 → 10≤ordinaryContacts G (lows H) u →
      (∑ v∈P,(bareContacts G H v-3))≤2 := by
  intro H x gx dx P u hu hd hg hl
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨uh,up⟩ := mem_filter.mp hu
  obtain ⟨T,ti,ts,four,sub,keep⟩ := six_exchange c ha hd hg hl
  have xt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,bare_symm up⟩,xh⟩)
  have ut : u∉T := fun h => ti xt h up.1.ne up.1
  exact six_columns hH ti four xt dx up uh hd keep (other_column c hH ha cut ti ts four xh xt gx dx uh ut hd keep)

#print axioms six_row_cap
end Erdos151.Order67.TenSlack
