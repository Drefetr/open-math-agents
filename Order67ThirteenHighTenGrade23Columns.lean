import Order67ThirteenHighTenGrade23Profile

/-! The exterior contact bound is attained in every column at bonus 23. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 EightExterior RankTenJoint
open ManyHigh (bareRow)
open scoped Classical

theorem grade23_columns {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    let d := bareContacts G H
    23≤(∑ y∈P,(bareDegree G y-5)) →
    (∑ v∈P,d v)=18 ∧ ∀ v∈H, v∉P → 2≤bareContacts G P v := by
  intro H x hx10 hx8 P d hB0
  obtain ⟨rows,one,two,three⟩ := grade23_profile hG hc hn ha x hx10 hx8 hB0
  have val (v) (hv : v∈P) : d v =
      (if d v=1 then 1 else 0)+(if d v=2 then 2 else 0)+(if d v=3 then 3 else 0) := by
    rcases rows v hv with h|h|h <;> unfold d <;> rw [h.1] <;> decide
  have D := sum_congr rfl val
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,
    sum_const,sum_const,sum_const,one,two,three] at D
  have dt : (∑ v∈P,d v)=18 := by simpa using D
  refine ⟨dt,?_⟩
  obtain ⟨_,he,_,_,_⟩ := rank_ten_original_eight_twenty_three hG hc hn ha x hx10 hx8
  let J := bareRow G x
  let E := bareHighExcess G H J
  have hH : H.card=13 := hc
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
  change E≤8 at he
  have pt (v) (_ : v∈H \ J) : bareContacts G P v≤2+(bareContacts G P v-2) := by omega
  have all := score_at_member (H \ J) _ _ 0 pt (by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hO,hE,hcSum]
    change 10+E≤(∑ v∈P,d v)+0
    rw [dt]
    exact Nat.add_le_add_left he 10)
  intro v vh vp
  have out : v∈H \ J := mem_sdiff.mpr ⟨vh,fun h => vp (by rw [←hPJ]; exact mem_inter.mpr ⟨h,vh⟩)⟩
  have := all v out
  omega

#print axioms grade23_columns
end Erdos151.Order67.TenSlack
