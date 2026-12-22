import Order67ThirteenHighTenFiveOverlap
import Order67ThirteenHighTenFiveSixGrade
import Order67ThirteenHighTenFiveUniqueSix
import Order67ThirteenHighTenSixUniqueFive

/-! Grade-ten vertices of high degrees six and five cannot continue to a third grade-ten vertex. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open scoped Classical

theorem no_six_five_five {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x y z, bareDegree G x=10 → bareDegree G y=10 → bareDegree G z=10 →
      bareContacts G H x=6 → bareContacts G H y=5 → bareContacts G H z=5 →
      Bare G x y → Bare G y z → x≠z → False := by
  intro H x y z gx gy gz dx dy dz xy yz xz
  let A := H.filter (Bare G x)
  let B := H.filter (Bare G z)
  let C := H.filter (Bare G y)
  have hH : H.card=13 := hc
  have ac : A.card=6 := dx
  have bc : B.card=5 := dz
  have cc : C.card=5 := dy
  have yh : y∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have yb : y∈B := mem_filter.mpr ⟨yh,bare_symm yz⟩
  have ya : y∈A := mem_filter.mpr ⟨yh,xy⟩
  have no : ¬Bare G z x := fun h => h.2 ⟨y,yz.1,xy.1.symm⟩
  have meet : (A∩B).card+44≤∑ v∈B,bareDegree G v :=
    five_overlap hG hc hn ha z gz dz x xz no
  have hi : (∑ v∈B,bareDegree G v)≤47 := (rank_ten_original_five_profile hG hc hn ha z gz dz).2.1
  have da : Disjoint A C := adjacent_disjoint_high xy
  have db : Disjoint B C := adjacent_disjoint_high (bare_symm yz)
  have incl : A∪B⊆H \ C := by
    intro v hv
    have vh := (union_subset (show A⊆H from filter_subset _ _) (show B⊆H from filter_subset _ _)) hv
    exact mem_sdiff.mpr ⟨vh,disjoint_left.mp (disjoint_union_left.mpr ⟨da,db⟩) hv⟩
  have n : (H \ C).card=8 := by
    rw [card_sdiff_of_subset (show C⊆H from filter_subset _ _),hH,cc]
  have sz := card_le_card incl
  have t := card_union_add_card_inter A B
  have cov : A∪B=H \ C := eq_of_subset_of_card_le incl (by omega)
  have gc : (A∩B).card=3 := by omega
  have gsum : (∑ v∈C,bareDegree G v)=46 := five_six_grade hG hc hn ha y gy dy x (bare_symm xy) gx dx
  let R := (A∩B).erase y
  have nr : R.card=2 := by unfold R; rw [card_erase_of_mem (mem_inter.mpr ⟨ya,yb⟩),gc]
  have lows (v) (hv : v∈R) : bareDegree G v≤8 := by
    obtain ⟨vy,m⟩ := mem_erase.mp hv
    obtain ⟨va,vb⟩ := mem_inter.mp m
    have xv := (mem_filter.mp va).2
    have zv := (mem_filter.mp vb).2
    let D := H.filter (Bare G v)
    have sub : D⊆C := by
      intro w hw
      by_contra wc
      have h : w∈H \ C := mem_sdiff.mpr ⟨(mem_filter.mp hw).1,wc⟩
      rw [←cov] at h
      rcases mem_union.mp h with a|b
      · exact disjoint_left.mp (adjacent_disjoint_high xv) a hw
      · exact disjoint_left.mp (adjacent_disjoint_high zv) b hw
    have nv : ¬Bare G y v := fun h => disjoint_left.mp da va (mem_filter.mpr ⟨(mem_filter.mp va).1,h⟩)
    have le : (D∩C).card+44≤∑ w∈C,bareDegree G w := five_overlap hG hc hn ha y gy dy v vy nv
    rw [show D∩C=D from Subset.antisymm inter_subset_left (fun w hw => mem_inter.mpr ⟨hw,sub hw⟩)] at le
    have small : bareContacts G H v≤2 := by change D.card≤2; omega
    have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
    by_contra! big
    have low (w : Fin 67) (wh : w∉H) : bareDegree G w≤5 := by
      by_contra! a
      exact wh (mem_filter.mpr ⟨mem_univ _,a⟩)
    have lo : (ElevenHighThirteen.lows H).filter (Bare G v)⊆univ.filter fun w => Bare G v w ∧ bareDegree G w≤5 :=
      fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2,low w (mem_sdiff.mp (mem_filter.mp hw).1).2⟩
    have sp : ElevenHighThirteen.spokes G H v≤6 := (card_le_card lo).trans (cut v big)
    have := ManyHigh.bare_row_cut (G:=G) (H:=H) v
    omega
  have rsub : R⊆B := (erase_subset _ _).trans inter_subset_right
  have s := sum_le_sum lows
  have o := sum_le_sum (s:=B \ R) (fun v _ => (bare_degree_le_independence_number G v).trans_eq ha)
  rw [sum_const,smul_eq_mul,nr] at s
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset rsub,bc,nr] at o
  have := sum_sdiff (f:=bareDegree G) rsub
  omega

#print axioms no_six_five_five
end Erdos151.Order67.TenSlack
