import Order67ThirteenHighTenGrade23Shape
import Order67ThirteenHighTenExteriorTwentyThree
import Order67ThirteenHighTenSixRowCap
import Order67ThirteenHighTenSevenZero
import Order67ThirteenHighTenSevenExchange
import Order67ThirteenHighTenNoPivot

/-! At bonus 23 all eight high neighbours have prescribed grades and high-contact counts. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 EightExterior RankTenJoint
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical

theorem seven_row_zero {G : Graph} (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    ∀ u∈P, bareContacts G H u=2 → bareDegree G u=7 → 8≤ordinaryContacts G (lows H) u →
      (∑ v∈P,(bareContacts G H v-3))≤0 := by
  intro H x gx dx P u hu hd hg hl
  have hH : H.card=13 := hc
  have low (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have c : ManyHigh.Context G H := ⟨hG,hn,by omega,low,fun v _ => bare_low_spokes_le_eight hG hn low v⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have xh : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨uh,up⟩ := mem_filter.mp hu
  obtain ⟨T,ti,ts,four,sub,keep⟩ := seven_exchange c ha hd hg hl
  have xt := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,bare_symm up⟩,xh⟩)
  have ut : u∉T := fun h => ti xt h up.1.ne up.1
  exact seven_zero hH ti four xt dx up uh hd keep (other_column c hH ha cut ti ts four xh xt gx dx uh ut hd (by omega))

theorem grade23_profile {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let l := fun y => ordinaryContacts G (lows H) y-purity G y
    23≤(∑ y∈P,(bareDegree G y-5)) →
    (∀ y∈P, (d y=1 ∧ bareDegree G y=8) ∨ (d y=2 ∧ bareDegree G y=7 ∧ 9≤l y) ∨
      (d y=3 ∧ bareDegree G y=9)) ∧
    (P.filter fun y => d y=1).card=1 ∧ (P.filter fun y => d y=2).card=4 ∧
    (P.filter fun y => d y=3).card=3 := by
  intro H x hx10 hx8 P d l hB0
  obtain ⟨hb,_,hD,_,_⟩ := rank_ten_original_eight_twenty_three hG hc hn ha x hx10 hx8
  let J := bareRow G x
  let E := bareHighExcess G H J
  let b (y : Fin 67) := bareDegree G y-5
  let B := ∑ y∈P,b y
  let L := ∑ y∈P,l y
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
  have hWeight (w : Nat) : w*(15+E)+60 ≤ w*B+L := by
    have hw := (eight_high_neighbourhood_weights ctx hH ha hHigh hx10 hx8 w
      (fun y => w*b y+G.degree y) (fun y => w*b y+l y)
      (fun _ _ => Nat.le_add_right _ _) (fun _ _ => by dsimp [l,b]; omega)).2.2
    change w*(15+E)+60 ≤ ∑ y ∈ P,(w*b y+l y) at hw
    rw [sum_add_distrib,← mul_sum] at hw
    exact hw

  have hd (y : Fin 67) (hy : y∈P) : 1≤d y ∧ d y≤5 := by
    have hb := (mem_filter.mp hy).2
    refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hb⟩⟩,?_⟩
    change bareContacts G H y ≤ 5
    rw [←hCross y hy,←hO]
    exact card_le_card (filter_subset _ _)
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  have hL : 60≤L := by have := hWeight 0; simpa using this
  have eq : 23=∑ y∈P,(bareDegree G y-5) := Nat.le_antisymm hB0 hb
  have row (y) (hy : y∈P) : rowOK (d y) (bareDegree G y) (l y) false false=true := by
    apply eight_exterior_physical_row ctx hH ha hHigh (mem_filter.mp hy).1 (hd y hy).1 (hd y hy).2
    · intro h
      exact (no_pivot ctx hH ha cut hxH hx10 hx8 hy (Or.inr h)).elim
    · intro h g
      exact (no_pivot ctx hH ha cut hxH hx10 hx8 hy (Or.inl ⟨h,g⟩)).elim
  apply grade23_shape hPc hD eq hL row
  apply grade23_thin hPc hD eq hL row
  · intro u hu hd hg hl
    apply six_row_cap hG hc hn ha x hx10 hx8 u hu hd hg
    exact hl.trans (Nat.sub_le _ _)
  · intro u hu hd hg hl
    apply seven_row_zero hG hc hn ha x hx10 hx8 u hu hd hg
    exact hl.trans (Nat.sub_le _ _)

#print axioms seven_row_zero
#print axioms grade23_profile
end Erdos151.Order67.TenSlack
