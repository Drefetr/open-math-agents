import Order67ThirteenHighTenFiveLowCoverage
import Order67ThirteenHighTenFiveSpokes

/-! A five-high grade-ten vertex has one to three grade-ten bare neighbours. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bareRow bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_five_profile {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    let P := H.filter (Bare G x)
    let t := (P.filter fun v => bareDegree G v=10).card
    46≤(∑ v∈P,bareDegree G v) ∧ (∑ v∈P,bareDegree G v)≤47 ∧
    27≤(∑ v∈P,spokes G H v) ∧ 28≤(∑ v∈P,ordinaryContacts G (lows H) v) ∧ 1≤t ∧ t≤3 := by
  intro H x gx dx P t
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have high (v : Fin 67) (hv : v∈H) : 5≤bareDegree G v := (by decide : 5≤6).trans (mem_filter.mp hv).2
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have pc : P.card=5 := dx
  have pos (v) (hv : v∈P) : 1≤bareContacts G H v :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,bare_symm (mem_filter.mp hv).2⟩⟩
  have sp : 27≤∑ v∈P,spokes G H v := five_spokes c hH ha cut xh gx dx
  have ord : 28≤∑ v∈P,ordinaryContacts G (lows H) v := five_low_coverage c hH ha cut xh gx dx
  have lb := grade_ten_bare_high_grade_sum c ha gx
  rw [dx] at lb
  have pt (v) (hv : v∈P) : bareDegree G v+spokes G H v≤15 :=
    grade_budget c hH ha cut (mem_filter.mp hv).1
  have total := sum_le_sum pt
  rw [sum_add_distrib,sum_const,smul_eq_mul,pc] at total
  have ub : (∑ v∈P,bareDegree G v)≤47 := by
    by_contra! big
    have exactRows := EightExterior.score_at_member P _ _ 0 pt (by
      rw [sum_const,smul_eq_mul,pc,sum_add_distrib]
      omega)
    have o (v) (hv : v∈P) : ordinaryContacts G (lows H) v≤ spokes G H v :=
      tight_neighbour_low c hH ha high (mem_filter.mp hv).1 (pos v hv) (by simpa using exactRows v hv)
    have := sum_le_sum o
    omega
  refine ⟨lb,ub,sp,ord,?_,?_⟩
  · have one (v) (_ : v∈P) : bareDegree G v≤9+(if bareDegree G v=10 then 1 else 0) := by
      have := (bare_degree_le_independence_number G v).trans_eq ha
      split <;> omega
    have r := sum_le_sum one
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,pc] at r
    change 46≤∑ v∈P,bareDegree G v at lb
    unfold t
    omega
  · have three (v) (hv : v∈P) :
        spokes G H v+1+(if bareDegree G v=10 then 4 else 0)≤bareDegree G v := by
      have := pos v hv
      have := pt v hv
      have := bare_row_cut (G:=G) (H:=H) v
      split <;> omega
    have r := sum_le_sum three
    rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,pc] at r
    unfold t
    omega

#print axioms rank_ten_original_five_profile
end Erdos151.Order67.TenSlack
