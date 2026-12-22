import Order67ThirteenHighTenSixRowPenalty
import Order67ThirteenHighTenSixUniqueFive
import Order67ThirteenHighTenSixWeights

/-! A six-high centre has bonus at most 24 and at most one five-contact ten. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 RankTenJoint
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical


theorem rank_ten_original_six_refined {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=6 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    let B := ∑ v∈P,(bareDegree G v-5)
    let E := bareHighExcess G H (bareRow G x)
    21≤B ∧ B≤24 ∧ 4≤E ∧ E≤7 ∧ 17+E≤B ∧ (∑ v∈P,d v)≤21 ∧
      (P.filter fun y => bareDegree G y=10 ∧ d y=5).card≤1 ∧
      (B=24 → ∃ y∈P,bareDegree G y=10 ∧ d y=5) := by
  intro H x hx10 hx6 P d B E
  let l := fun v => ordinaryContacts G (lows H) v-purity G v
  let J := bareRow G x
  let b := fun v => bareDegree G v-5
  let L := ∑ v∈P,l v
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x ∈ H := by by_contra hh; have := hLow x hh; omega
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=6 := hx6
  have hPJ : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hO : (H \ J).card=7 := by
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
  have hE : (∑ z ∈ H \ J,(bareContacts G P z-2)) = E := by
    unfold J at hPJ ⊢
    simp only [E,bareHighExcess,hPJ]
  rw [hE] at hOver
  have wt (w : Nat) : 4≤E ∧ w*(17+E)+32≤w*B+L := by
    obtain ⟨a,_,t⟩ := six_high_neighbourhood_weights ctx hH ha hHigh hx10 hx6 w
      (fun y => w*b y+G.degree y) (fun y => w*b y+l y)
      (fun _ _ => Nat.le_add_right _ _) (fun _ _ => by dsimp [l,b]; omega)
    change w*(17+E)+32≤∑ y∈P,(w*b y+l y) at t
    rw [sum_add_distrib,←mul_sum] at t
    exact ⟨a,t⟩
  have cut := original_six_spokes_above_eight hG hc hn (Or.inl ha)
  let U := P.filter fun y => bareDegree G y=10 ∧ d y=5
  have one : U.card≤1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yp,gy,dy⟩ := mem_filter.mp hy
    obtain ⟨zp,gz,dz⟩ := mem_filter.mp hz
    by_contra ne
    have small : d z≤4 := six_five_others hG hc hn ha x hx10 hx6 y yp gy dy z zp (Ne.symm ne)
    omega
  have pt (v) (hv : v∈P) : 7*b v+2*l v≤35+d v+(if bareDegree G v=10 ∧ d v=5 then 3 else 0) :=
    six_row_with_penalty ctx hH ha cut hHigh hxH hx10 hx6 (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have r := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,hPc,←mul_sum,←mul_sum] at r
  change 7*B+2*L≤6*35+(∑ v∈P,d v)+U.card*3 at r
  change (∑ v∈P,d v)≤7*2+E at hOver
  obtain ⟨emin,lmin⟩ := wt 0
  have large := (wt 200).2
  refine ⟨by omega,by omega,emin,by omega,by omega,by omega,one,?_⟩
  intro eq
  have pos : 0<U.card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,mem_filter.mp hy⟩

#print axioms rank_ten_original_six_refined
end Erdos151.Order67.TenSlack
