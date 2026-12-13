import Order67ThirteenHighTenFiveStrictCoverage
import Order67ThirteenHighTenSixFiveEquality
import Order67ThirteenHighTenFiveTriple

/-! A five-contact ten would have precisely two neighbours of its own type. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_only_five {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    ∀ y, Bare G x y → bareDegree G y=10 → bareContacts G H y=5 := by
  intro H x gx dx y xy gy
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have yh : y∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have lim : bareContacts G H y≤6 := rank_ten_original_five_mate hG hc hn ha x gx dx y xy gy
  have small := (initial_high_caps c hH ha yh).2.2.1
  by_contra ne
  have dy : bareContacts G H y=6 := by omega
  have := (six_five_equality hG hc hn ha y x gy gx dy dx (bare_symm xy)).1
  have := five_strict_coverage hG hc hn ha x gx dx
  omega

theorem five_cycle_profile {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    (∀ v∈H, bareDegree G v=9 → ordinaryContacts G (lows H) v≤6) →
    (∀ x, bareDegree G x=10 → bareContacts G H x=5 →
      (∑ v∈H.filter (Bare G x),ordinaryContacts G (lows H) v)=29 →
      ∀ v∈H.filter (Bare G x),9≤bareDegree G v → spokes G H v≤5) →
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
    let P := H.filter (Bare G x)
    (P.filter fun v => bareDegree G v=10 ∧ bareContacts G H v=5).card=2 ∧
    (∑ v∈P,bareDegree G v)=46 ∧ (P.filter fun v => bareDegree G v≤8).card≤1 := by
  intro H nine strict x gx dx P
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  let T := P.filter fun v => bareDegree G v=10
  let L := P.filter fun v => bareDegree G v≤8
  have eq : (P.filter fun v => bareDegree G v=10 ∧ bareContacts G H v=5)=T := by
    ext v
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,five_only_five hG hc hn ha x gx dx v (mem_filter.mp h.1).2 h.2⟩⟩
  have pc : P.card=5 := dx
  have t : T.card≤2 := eq ▸ (show (P.filter fun v => bareDegree G v=10 ∧ bareContacts G H v=5).card≤2 from
    five_no_triple hG hc hn ha x gx dx)
  have lb : 46≤∑ v∈P,bareDegree G v := (rank_ten_original_five_profile hG hc hn ha x gx dx).1
  have o : 29≤∑ v∈P,ordinaryContacts G (lows H) v := five_strict_coverage hG hc hn ha x gx dx
  have g (v) (_ : v∈P) :
      bareDegree G v+(if bareDegree G v≤8 then 1 else 0)≤9+(if bareDegree G v=10 then 1 else 0) := by
    have := (bare_degree_le_independence_number G v).trans_eq ha
    split_ifs <;> omega
  have s := sum_le_sum g
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,pc,mul_one,mul_one] at s
  change (∑ v∈P,bareDegree G v)+L.card≤5*9+T.card at s
  have pos : 1≤L.card := by
    by_contra! no
    have pt (v) (hv : v∈P) :
        ordinaryContacts G (lows H) v+(if bareDegree G v=10 then 1 else 0)≤6 := by
      have vh := (mem_filter.mp hv).1
      have top := (bare_degree_le_independence_number G v).trans_eq ha
      have lower : ¬bareDegree G v≤8 := fun h =>
        (by omega : ¬0<L.card) (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩)
      split
      · rename_i gv
        have dv : bareContacts G H v=5 := five_only_five hG hc hn ha x gx dx v (mem_filter.mp hv).2 gv
        have lim := (initial_high_caps c hH ha vh).2.2.2.2
        simp only [gv,if_true] at lim
        have pay : purity G v≤1 := by unfold purity; split <;> decide
        omega
      have := nine v vh (by omega)
      omega
    have su := sum_le_sum pt
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,pc,mul_one] at su
    change (∑ v∈P,ordinaryContacts G (lows H) v)+T.card≤5*6 at su
    have exact29 : (∑ v∈P,ordinaryContacts G (lows H) v)=29 := by omega
    have cap (v) (hv : v∈P) : spokes G H v≤5 := by
      apply strict x gx dx exact29 v hv
      by_contra! small
      have : 0<L.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩
      omega
    have upper := sum_le_sum cap
    rw [sum_const,smul_eq_mul,pc] at upper
    have sp : 27≤∑ v∈P,spokes G H v := (rank_ten_original_five_profile hG hc hn ha x gx dx).2.2.1
    omega
  rw [eq]
  change T.card=2 ∧ (∑ v∈P,bareDegree G v)=46 ∧ L.card≤1
  omega

#print axioms five_only_five
#print axioms five_cycle_profile
end Erdos151.Order67.TenSlack
