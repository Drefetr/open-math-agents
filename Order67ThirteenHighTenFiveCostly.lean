import Order67ThirteenHighTenMixedSwap

/-! A high with at least five spokes and grade at least nine. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_costly {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    ∃ a∈H.filter (Bare G x), 9≤bareDegree G a ∧ 5≤ spokes G H a := by
  intro H x gx dx
  let C := H.filter (Bare G x)
  have cc : C.card=5 := dx
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  obtain ⟨lb,_,sp,_⟩ := rank_ten_original_five_profile hG hc hn ha x gx dx
  change 27≤∑ v∈C,spokes G H v at sp
  change 46≤∑ v∈C,bareDegree G v at lb
  by_contra! no
  have pt (v) (hv : v∈C) : 3*bareDegree G v+2*spokes G H v≤38 := by
    have := grade_budget c hH ha cut (mem_filter.mp hv).1
    have := (bare_degree_le_independence_number G v).trans_eq ha
    have := no v hv
    omega
  have := sum_le_sum pt
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul,cc] at this
  omega

#print axioms five_costly
end Erdos151.Order67.TenSlack
