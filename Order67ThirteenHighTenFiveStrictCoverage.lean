import Order67ThirteenHighTenFiveCostly
import Order67ThirteenHighTenFiveAnchorFourTerra
import Order67ThirteenHighTenFiveLowEqualityLuna

/-! Two private low neighbours preclude equality in the low coverage bound. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_strict_coverage {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    29≤∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v := by
  intro H x gx dx
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have lb := five_low_coverage c hH ha cut xh gx dx
  by_contra! small
  have eq28 : (∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v)=28 := by omega
  obtain ⟨pair,only⟩ := five_grade_ten_low_equality_profile c hH ha cut xh gx dx eq28
  obtain ⟨a,ac,ga,sa⟩ := five_costly hG hc hn ha x gx dx
  let J := bareRow G x
  have ji : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have eq : J∩H=H.filter (Bare G x) := by ext z; simp [J,bareRow,and_comm]
  have aj : a∈J∩H := by rw [eq]; exact ac
  obtain ⟨ah,xa⟩ := mem_filter.mp ac
  have cost : (∑ z∈J∩H,bareDegree G z)≤38+bareDegree G a := by
    rw [eq]
    exact (rank_ten_original_five_profile hG hc hn ha x gx dx).2.1.trans (by omega)
  have lim := RankTenJoint.five_high_anchor_other_high_at_most_four c ha gx dx aj only
  have smallA : spokes G H a≤4 := by
    refine le_trans (card_le_card ?_) lim
    intro u hu
    obtain ⟨ul,au⟩ := mem_filter.mp hu
    have uj : u∉J := fun h => ji (mem_inter.mp aj).1 h au.1.ne au.1
    have uh := (mem_sdiff.mp ul).2
    have out : u∈lows H \ J := mem_sdiff.mpr ⟨ul,uj⟩
    obtain ⟨z,hz,uz⟩ := five_private c hH ha cut xh gx dx ah xa u uh uj
    obtain ⟨za,zj⟩ := mem_erase.mp hz
    by_cases zh : z∈H
    · exact mem_filter.mpr ⟨out,au,z,mem_erase.mpr ⟨za,mem_inter.mpr ⟨zj,zh⟩⟩,uz⟩
    have zi : z∈J \ H := mem_sdiff.mpr ⟨zj,zh⟩
    obtain ⟨p,po,q,qo,pq,hp,hq⟩ := pair z zi
    exact (mixed_swap c ha gx dx rfl aj zi cost uj uh au.1.symm uz (only u out)
      ⟨p,q,hp,hq,pq,(mem_sdiff.mp (mem_sdiff.mp po).1).2,(mem_sdiff.mp (mem_sdiff.mp qo).1).2⟩).elim
  exact (by decide : ¬5≤4) (le_trans sa smallA)

#print axioms five_strict_coverage
end Erdos151.Order67.TenSlack
