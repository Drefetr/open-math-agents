import Order67ThirteenHighTenNoSixFiveFive
import Order67ThirteenHighTenFourRetained
import Order67ThirteenHighTenFiveMate

/-! A six-five edge forces equality at twenty-eight ordinary contacts. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open ManyHigh (bare_row_cut)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem six_five_equality {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x y, bareDegree G x=10 → bareDegree G y=10 →
      bareContacts G H x=6 → bareContacts G H y=5 → Bare G x y →
      let C := H.filter (Bare G y)
      (∑ v∈C,ordinaryContacts G (lows H) v)=28 ∧
      ∃ v∈C, bareDegree G v=9 ∧ 5≤ spokes G H v := by
  intro H x y gx gy dx dy xy C
  let A := H.filter (Bare G x)
  let R := C.erase x
  have hH : H.card=13 := hc
  have low (v : Fin 67) (hv : v∉H) : bareDegree G v≤5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have high (v : Fin 67) (hv : v∈H) : 5≤bareDegree G v := (by decide : 5≤6).trans (mem_filter.mp hv).2
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have ac : A.card=6 := dx
  have cc : C.card=5 := dy
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have yh : y∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have xc : x∈C := mem_filter.mpr ⟨xh,bare_symm xy⟩
  have ya : y∈A := mem_filter.mpr ⟨yh,xy⟩
  have rc : R.card=4 := by unfold R; rw [card_erase_of_mem xc,cc]
  have lim (v) (hv : v∈R) : bareDegree G v≤9 := by
    obtain ⟨vx,vc⟩ := mem_erase.mp hv
    obtain ⟨vh,yv⟩ := mem_filter.mp vc
    have ht := initial_high_caps c hH ha vh
    by_contra! h
    have gv : bareDegree G v=10 := by omega
    have up : bareContacts G H v≤6 := rank_ten_original_five_mate hG hc hn ha y gy dy v yv gv
    have lo : 5≤bareContacts G H v := by by_contra! h; have := ht.2.2.1 h; omega
    by_cases dv : bareContacts G H v=5
    · exact no_six_five_five hG hc hn ha x y v gx gy gv dx dy dv xy yv vx.symm
    exact vx (card_le_one.mp (five_unique_six hG hc hn ha y gy dy) v
      (mem_filter.mpr ⟨vc,gv,show bareContacts G H v=6 by omega⟩) x (mem_filter.mpr ⟨xc,gx,dx⟩))
  have sum : (∑ v∈C,bareDegree G v)=46 := five_six_grade hG hc hn ha y gy dy x (bare_symm xy) gx dx
  have er (f : Fin 67 → Nat) : (∑ v∈R,f v)+f x=∑ v∈C,f v := sum_erase_add C f xc
  have ge := EightExterior.score_at_member R _ _ 0 lim (by
    rw [sum_const,smul_eq_mul,rc]
    have := er (bareDegree G)
    omega)
  have nine (v) (hv : v∈R) : bareDegree G v=9 := by
    have := ge v hv
    have := lim v hv
    omega
  obtain ⟨_,_,sp,ord,_⟩ := rank_ten_original_five_profile hG hc hn ha y gy dy
  change 27≤∑ v∈C,spokes G H v at sp
  change 28≤∑ v∈C,ordinaryContacts G (lows H) v at ord
  have sx := bare_row_cut (G:=G) (H:=H) x
  have cap (v) (hv : v∈R) : spokes G H v≤6 := by
    have := grade_budget c hH ha cut (mem_filter.mp (mem_erase.mp hv).2).1
    have := nine v hv
    omega
  have sl := EightExterior.score_at_member R _ _ 1 cap (by
    rw [sum_const,smul_eq_mul,rc]
    have := er (spokes G H)
    omega)
  have top (v) (hv : v∈R) : ordinaryContacts G (lows H) v≤6 := by
    obtain ⟨vh,yv⟩ := mem_filter.mp (mem_erase.mp hv).2
    have gv := nine v hv
    have := sl v hv
    have := cap v hv
    have := bare_row_cut (G:=G) (H:=H) v
    by_cases d : bareContacts G H v=4
    · by_contra! h
      have ten := four_nine_tens c ha gv d (by omega)
      let P := H.filter (Bare G v)
      have pc : P.card=4 := d
      have dis : Disjoint P C := adjacent_disjoint_high (bare_symm yv)
      have sub : P.erase y⊆H \ (A∪C) := by
        intro z hz
        obtain ⟨zy,zp⟩ := mem_erase.mp hz
        have zh := (mem_filter.mp zp).1
        refine mem_sdiff.mpr ⟨zh,fun m => ?_⟩
        rcases mem_union.mp m with za|zc
        · have small : bareContacts G H z≤4 := six_five_others hG hc hn ha x gx dx y ya gy dy z za zy
          have := (initial_high_caps c hH ha zh).2.2.1 (by omega)
          have := ten z zp
          omega
        exact disjoint_left.mp dis zp zc
      have size := card_le_card sub
      have incl : A∪C⊆H := union_subset (filter_subset _ _) (filter_subset _ _)
      have da : Disjoint A C := adjacent_disjoint_high xy
      rw [card_erase_of_mem (show y∈P from mem_filter.mpr ⟨yh,bare_symm yv⟩),pc,
        card_sdiff_of_subset incl,card_union_of_disjoint da,hH,ac,cc] at size
      omega
    exact (tight_neighbour_low c hH ha high vh (by omega) (by omega)).trans (cap v hv)
  have upper := sum_le_sum top
  rw [sum_const,smul_eq_mul,rc] at upper
  have := er (ordinaryContacts G (lows H))
  have lx := (initial_high_caps c hH ha xh).2.2.2.2
  simp only [gx,if_true] at lx
  have pay : purity G x≤1 := by unfold purity; split <;> decide
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<R.card by omega)
  have := sl v hv
  exact ⟨by omega,v,(mem_erase.mp hv).2,nine v hv,by omega⟩

#print axioms six_five_equality
end Erdos151.Order67.TenSlack
