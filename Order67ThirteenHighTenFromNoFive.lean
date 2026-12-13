import Order67ThirteenHighTenPrivateContradiction
import Order67ThirteenHighTenNoFiveStrongRowTerra
import Order67ThirteenHighTenSevenHigh

/-! Private-fibre elimination of the last two possible high degrees at grade ten. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_from_no_five {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    (∀ x, bareDegree G x=10 → bareContacts G H x=5 → False) →
    PrivateDegreeRows G H ∧ ∀ x, bareDegree G x≤9 := by
  intro H no
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have high (v : Fin 67) (hv : v∈H) : 6≤bareDegree G v := (mem_filter.mp hv).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have rows : PrivateDegreeRows G H := by
    intro v vh pos g d u
    obtain ⟨a,b,_,i,e,f⟩ := no_five_ten_strong_high_row c hH ha cut high (fun v _ => no v) vh pos
    have gg := grade_budget c hH ha cut vh
    have part := bare_row_cut (G:=G) (H:=H) v
    unfold g d u
    exact ⟨by omega,e,f,fun h eq => b h (by omega),fun h => by omega,i⟩
  refine ⟨rows,?_⟩
  intro x
  have top := (bare_degree_le_independence_number G x).trans_eq ha
  by_contra! h
  have gx : bareDegree G x=10 := by omega
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have lo := (initial_high_caps c hH ha xh).2.2.1
  have ge : 5≤bareContacts G H x := by
    by_contra! lt
    have := lo lt
    omega
  have ne : bareContacts G H x≠5 := no x gx
  have hi : bareContacts G H x≤7 := rank_ten_original_grade_ten_high_contacts_le_seven hG hc hn ha x gx
  have alt : bareContacts G H x=6 ∨ bareContacts G H x=7 := by omega
  exact private_contradiction hG hc hn ha rows x gx alt

#print axioms rank_ten_from_no_five
end Erdos151.Order67.TenSlack
