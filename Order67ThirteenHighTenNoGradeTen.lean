import Order67ThirteenHighTenGeneralSlack
import Order67ThirteenHighTenFivePrivate
import Order67ThirteenHighTenFiveSlackInjection
import Order67ThirteenHighTenNineLowCap
import Order67ThirteenHighTenFiveCycle
import Order67ThirteenHighTenFromNoFive

/-! Eliminate every grade-ten vertex in the original independence-ten counterexample. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_no_five {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 → False := by
  intro H
  apply five_cycle_impossible hG hc hn ha (rank_ten_original_nine_low_cap hG hc hn ha)
  intro x gx dx eq29 a ac ga
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have eq : bareRow G x∩H=H.filter (Bare G x) := by ext z; simp [bareRow,and_comm]
  have aj : a∈bareRow G x∩H := by rw [eq]; exact ac
  have cost : (∑ z∈bareRow G x∩H,bareDegree G z)≤38+bareDegree G a := by
    rw [eq]
    exact (rank_ten_original_five_profile hG hc hn ha x gx dx).2.1.trans (by omega)
  have bound := five_spoke_injection c hH ha cut xh gx dx aj cost
  let J := bareRow G x
  have js : J.card=10 := (TwelveHighUpper.bare_row_card x).trans gx
  have width : (J∩H).card=5 := (ManyHigh.bare_row_cut (G:=G) (H:=H) x).2.trans dx
  have loc := ordinary_local_of_maximum_independent (G:=G) (TwelveHighUpper.bare_row_independent x) (js.trans ha.symm)
  have mark (v) (h : v∈J \ H) : ∃ w∈H,G.Adj v w := ⟨x,xh,(mem_filter.mp (mem_sdiff.mp h).1).2.1.symm⟩
  have miss (b) (bj : b∈J∩H) (u) (uh : u∉H) (priv : OrdinaryPrivateAt G J b u) : False := by
    obtain ⟨z,hz,uz⟩ := five_private c hH ha cut xh gx dx (mem_inter.mp bj).2
      (mem_filter.mp (mem_inter.mp bj).1).2 u uh priv.1
    exact priv.2.2 z (mem_erase.mp hz).2 (mem_erase.mp hz).1 uz
  have slack := general_slack c hH loc js width mark miss
  change (∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v)=29 at eq29
  rw [eq,eq29] at slack
  change spokes G H a≤5
  omega

theorem rank_ten_original_no_grade_ten {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    PrivateDegreeRows G H ∧ ∀ x, bareDegree G x≤9 :=
  rank_ten_from_no_five hG hc hn ha (rank_ten_original_no_five hG hc hn ha)

#print axioms rank_ten_original_no_five
#print axioms rank_ten_original_no_grade_ten
end Erdos151.Order67.TenSlack
