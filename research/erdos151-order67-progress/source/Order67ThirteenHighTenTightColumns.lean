import Order67ThirteenHighTenGrade23Profile
import Order67ThirteenHighTenGrade23Selected

/-! The exterior contact bound is attained in every column at bonus 23. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13 EightExterior RankTenJoint
open ManyHigh (bareRow)
open scoped Classical

theorem tight_columns {G : Graph} {H : Finset (Fin 67)} {x : Fin 67}
    (hH : H.card=13) (hx8 : bareContacts G H x=8)
    (he : bareHighExcess G H (bareRow G x)≤7) :
    let P := H.filter (Bare G x)
    (∑ v∈P,bareContacts G H v)=17 → ∀ v∈H, v∉P → 2≤bareContacts G P v := by
  intro P dt
  let J := bareRow G x
  let E := bareHighExcess G H J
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
  change E≤7 at he
  have pt (v) (_ : v∈H \ J) : bareContacts G P v≤2+(bareContacts G P v-2) := by omega
  have all := score_at_member (H \ J) _ _ 0 pt (by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hO,hE,hcSum]
    change 10+E≤(∑ v∈P,bareContacts G H v)+0
    rw [dt]
    exact Nat.add_le_add_left he 10)
  intro v vh vp
  have out : v∈H \ J := mem_sdiff.mpr ⟨vh,fun h => vp (by rw [←hPJ]; exact mem_inter.mpr ⟨h,vh⟩)⟩
  have := all v out
  omega

#print axioms tight_columns
end Erdos151.Order67.TenSlack
