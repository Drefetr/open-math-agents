import Order67ThirteenHighTenExteriorNine
import Order67ThirteenHighTenGrade25ExcludedTerra

/-! Original eight-high pivot bounds, including equality at exterior excess nine. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph EightExterior
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical

theorem rank_ten_original_eight_twenty_four {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let J := bareRow G x
    let E := bareHighExcess G H J
    let B := ∑ y∈P,(bareDegree G y-5)
    B≤24 ∧ E≤9 ∧ (∑ y∈P,d y)≤19 ∧
      15+E+(∑ y∈J \ H,(5-bareDegree G y))≤B ∧
      (E=9 → B=24 ∧ (∀ y∈J \ H,bareDegree G y=5) ∧
        (∑ y∈univ \ J,(bareContacts G J y-2))=11) := by
  intro H x hx10 hx8 P d J E B
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x ∈ H := by by_contra hh; have := hLow x hh; omega
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=8 := hx8
  have hPJ : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hO : (H \ J).card=5 := by
    have hh := card_sdiff_add_card_inter H J
    rw [inter_comm,hPJ,hPc,hH] at hh
    omega
  have hCross (y : Fin 67) (hy : y ∈ P) : bareContacts G (H \ J) y = bareContacts G H y := by
    have hyJH : y ∈ J ∩ H := by rw [hPJ]; exact hy
    have hyJ := (mem_inter.mp hyJH).1
    have hZ : bareContacts G (H ∩ J) y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi hyJ (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    simpa only [hZ,add_zero] using bareContacts_partition (G := G) (I := H) (H := J) y
  have hcSum := sum_congr rfl hCross
  rw [sum_bareContacts_comm] at hcSum
  have hOver := sum_le_sum (s := H \ J) (fun z _ =>
    (by omega : bareContacts G P z ≤ 2+(bareContacts G P z-2)))
  rw [sum_add_distrib,sum_const,smul_eq_mul,hO,hcSum] at hOver
  have hE : (∑ z ∈ H \ J,(bareContacts G P z-2)) = E := by simp only [E,bareHighExcess,hPJ]
  rw [hE] at hOver
  have he : E≤9 := (rank_ten_original_eight_exterior_nine hG hc hn ha x hx10 hx8).2
  have hb : B≤24 := eight_pivot_grade_sum_le_twenty_four hG hc hn ha x hx10 hx8 (he.trans (by decide))
  have size : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have floor : 63≤ElevenHighThirteen.effective G J :=
    effective_floor_at_local_ten hG hn hi (ordinary_local_of_maximum_independent hi (size.trans ha.symm)) size
  have raw := bareDegree_sum_eq_effective_add_excess hi
  change (∑ y∈J,bareDegree G y)=ElevenHighThirteen.effective G J+∑ y∈univ \ J,(bareContacts G J y-2) at raw
  have hp := sum_congr rfl (fun y (hy : y∈P) =>
    Nat.sub_add_cancel (show 5≤bareDegree G y from (Nat.le_succ 5).trans (hHigh y (mem_filter.mp hy).1)))
  rw [sum_add_distrib,sum_const,smul_eq_mul,hPc] at hp
  change B+8*5=∑ y∈P,bareDegree G y at hp
  have lp (y) (hy : y∈J \ H) : bareDegree G y+(5-bareDegree G y)=5 := by
    have := hLow y (mem_sdiff.mp hy).2
    omega
  have hl := sum_congr rfl lp
  have part := card_sdiff_add_card_inter J H
  rw [hPJ] at part
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hl
  have split := sum_sdiff (f:=bareDegree G) (show J∩H⊆J from inter_subset_left)
  rw [sdiff_inter_self_left,hPJ] at split
  have mx : x∈H \ J := mem_sdiff.mpr ⟨hxH,fun h => (mem_filter.mp h).2.1.ne rfl⟩
  have f : bareContacts G J x=10 := by
    have eq : J.filter (Bare G x)=J := filter_eq_self.mpr fun z hz => (mem_filter.mp hz).2
    unfold bareContacts
    rw [eq,size]
  have p : bareContacts G P x=8 := by
    have eq : P.filter (Bare G x)=P := filter_eq_self.mpr fun z hz => (mem_filter.mp hz).2
    unfold bareContacts
    rw [eq,hPc]
  have sub : H \ J ⊆ univ \ J := fun y hy => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  have co : E+2≤∑ y∈univ \ J,(bareContacts G J y-2) := by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun y => bareContacts G J y-2) sub)
    rw [←hE,←sum_erase_add _ (fun y => bareContacts G P y-2) mx,
      ←sum_erase_add _ (fun y => bareContacts G J y-2) mx,p,f,add_assoc]
    have incl : P⊆J := hPJ ▸ inter_subset_left
    exact Nat.add_le_add_right (sum_le_sum fun y _ =>
      Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ incl)) 2) _
  change (∑ y∈P,d y)≤5*2+E at hOver
  refine ⟨hb,he,by omega,by omega,?_⟩
  intro eq
  refine ⟨by omega,?_,by omega⟩
  intro y hy
  have := single_le_sum (s:=J \ H) (f:=fun v => 5-bareDegree G v) (fun _ _ => Nat.zero_le _) hy
  have := hLow y (mem_sdiff.mp hy).2
  omega

#print axioms rank_ten_original_eight_twenty_four
end Erdos151.Order67.RankTenJoint
