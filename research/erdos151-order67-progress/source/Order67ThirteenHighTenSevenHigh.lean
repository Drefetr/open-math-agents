import Order67ThirteenHighTenGrade21Exchange
import Order67ThirteenHighTenGrade22Exchange
import Order67ThirteenHighTenSevenTrigger
import Order67ThirteenHighTenGrade22OriginalTerra
import Order67ThirteenHighTenNineRootExcluded

/-! No grade-ten vertex can have eight high contacts at independence ten. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 EightExterior RankTenJoint
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical


theorem eight_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    False := by
  intro H x hx10 hx8
  let P := H.filter (Bare G x)
  let d := bareContacts G H
  obtain ⟨_,_,_,lower,_⟩ := rank_ten_original_eight_twenty_three hG hc hn ha x hx10 hx8
  obtain ⟨_,hL,row,thin,trig⟩ := eight_seven_trigger hG hc hn ha x hx10 hx8
  have upper := eight_pivot_grade_sum_le_twenty_two hG hc hn ha x hx10 hx8
  let J := bareRow G x
  let E := bareHighExcess G H J
  let b (y : Fin 67) := bareDegree G y-5
  let B := ∑ y∈P,b y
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
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  change 15+E+_≤B at lower
  change B≤22 at upper
  change (∑ y∈P,d y)≤10+E at hOver
  by_cases small : E≤6
  · exact six_excess_impossible ctx hH ha cut hxH hx10 hx8 small row trig
  have big : 22≤B := by omega
  have cap : (∑ y∈P,d y)≤17 := by omega
  exact thin_exchange_impossible ctx hH ha cut hxH hx10 hx8 (show E≤7 by omega) cap big hL row thin

#print axioms eight_impossible

theorem rank_ten_original_grade_ten_high_contacts_le_seven {G : Graph}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x≤7 := by
  intro H x gx
  have h : bareContacts G H x≤8 := rank_ten_original_grade_ten_high_contacts_le_eight hG hc hn ha x gx
  by_contra! big
  exact eight_impossible hG hc hn ha x gx (Nat.le_antisymm h big)

#print axioms rank_ten_original_grade_ten_high_contacts_le_seven
end Erdos151.Order67.TenSlack
