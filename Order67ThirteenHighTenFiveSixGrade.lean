import Order67ThirteenHighTenFiveProfile

/-! A five-contact centre next to a six-contact ten attains the minimum grade sum. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem five_six_grade {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=5 →
      ∀ y, Bare G x y → bareDegree G y=10 → bareContacts G H y=6 →
      (∑ v∈H.filter (Bare G x),bareDegree G v)=46 := by
  intro H x gx dx y xy gy dy
  let P := H.filter (Bare G x)
  have pc : P.card=5 := dx
  have yh : y∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have yp : y∈P := mem_filter.mpr ⟨yh,xy⟩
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
  change (∑ v∈P,bareDegree G v)=46
  by_contra ne
  have big : 47≤∑ v∈P,bareDegree G v := by omega
  let Q := P.erase y
  have n : Q.card=4 := by unfold Q; rw [card_erase_of_mem yp,pc]
  have p (v) (hv : v∈Q) : bareDegree G v+spokes G H v≤15 :=
    grade_budget c hH ha cut (mem_filter.mp (mem_erase.mp hv).2).1
  have eqg : (∑ v∈Q,bareDegree G v)+bareDegree G y=∑ v∈P,bareDegree G v :=
    sum_erase_add _ _ yp
  have eqs : (∑ v∈Q,spokes G H v)+spokes G H y=∑ v∈P,spokes G H v :=
    sum_erase_add _ _ yp
  have eqo : (∑ v∈Q,ordinaryContacts G (lows H) v)+ordinaryContacts G (lows H) y=
      ∑ v∈P,ordinaryContacts G (lows H) v := sum_erase_add _ _ yp
  have split := bare_row_cut (G:=G) (H:=H) y
  have sum := sum_le_sum p
  rw [sum_const,smul_eq_mul,n,sum_add_distrib] at sum
  have exactRows := EightExterior.score_at_member Q _ _ 0 p (by
    rw [sum_const,smul_eq_mul,n,sum_add_distrib]
    omega)
  have o (v) (hv : v∈Q) : ordinaryContacts G (lows H) v≤ spokes G H v := by
    obtain ⟨vh,xv⟩ := mem_filter.mp (mem_erase.mp hv).2
    have d : 1≤bareContacts G H v := card_pos.mpr ⟨x,mem_filter.mpr ⟨xh,bare_symm xv⟩⟩
    exact tight_neighbour_low c hH ha high vh d (by simpa using exactRows v hv)
  have total := sum_le_sum o
  have lim := (initial_high_caps c hH ha yh).2.2.2.2
  simp only [gy,if_true] at lim
  have pay : purity G y≤1 := by unfold purity; split <;> decide
  omega

#print axioms five_six_grade
end Erdos151.Order67.TenSlack
