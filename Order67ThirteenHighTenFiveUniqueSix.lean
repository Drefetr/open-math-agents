import Order67ThirteenHighTenFiveProfile

/-! The five-to-six grade-ten edges form a matching on the five-contact side. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_unique_six {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
      ((H.filter (Bare G x)).filter fun v => bareDegree G v=10 ∧ bareContacts G H v=6).card≤1 := by
  intro H x gx dx
  let P := H.filter (Bare G x)
  have pc : P.card=5 := dx
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have high (v : Fin 67) (hv : v∈H) : 5≤bareDegree G v := (by decide : 5≤6).trans (mem_filter.mp hv).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  obtain ⟨lb,_,sp,ord,_⟩ := rank_ten_original_five_profile hG hc hn ha x gx dx
  change 46≤∑ v∈P,bareDegree G v at lb
  change 27≤∑ v∈P,spokes G H v at sp
  change 28≤∑ v∈P,ordinaryContacts G (lows H) v at ord
  let R := P.filter fun v => bareDegree G v=10 ∧ bareContacts G H v=6
  let i (v : Fin 67) := if bareDegree G v=10 ∧ bareContacts G H v=6 then 1 else 0
  have n : (∑ v∈P,i v)=R.card := by unfold i R; rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  change R.card≤1
  by_contra! big
  have p (v) (hv : v∈P) : bareDegree G v+spokes G H v+i v≤15 := by
    have := grade_budget c hH ha cut (mem_filter.mp hv).1
    have := bare_row_cut (G:=G) (H:=H) v
    unfold i
    split <;> omega
  have total := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,n,sum_const,smul_eq_mul,pc] at total
  have exactRows := EightExterior.score_at_member P _ _ 0 p (by
    rw [sum_add_distrib,sum_add_distrib,n,sum_const,smul_eq_mul,pc]
    omega)
  have o (v) (hv : v∈P) : ordinaryContacts G (lows H) v≤ spokes G H v := by
    obtain ⟨vh,xv⟩ := mem_filter.mp hv
    have d : 1≤bareContacts G H v := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,bare_symm xv⟩⟩
    have h := exactRows v hv
    unfold i at h
    split at h
    · rename_i b
      have lim := (initial_high_caps c hH ha vh).2.2.2.2
      simp only [b.1,if_true] at lim
      have pay : purity G v≤1 := by unfold purity; split <;> decide
      have := bare_row_cut (G:=G) (H:=H) v
      omega
    exact tight_neighbour_low c hH ha high vh d (by omega)
  have := sum_le_sum o
  omega

#print axioms five_unique_six
end Erdos151.Order67.TenSlack
