import Order67ThirteenHighTenSevenNarrow

/-! Grade budgets on the three other selected highs after a seven-row exchange. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (effective spokes)
open ElevenSlack (excess)
open scoped Classical
variable {G : Graph} {H T : Finset (Fin 67)} {x : Fin 67}

theorem selected_grade_bounds (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet T) (ts : T.card=10) (four : (T∩H).card=4)
    (xh : x∈H) (xt : x∈T) (gx : bareDegree G x=10) :
    let A := (T∩H).erase x
    23+excess G T ≤ (∑ v∈A,bareDegree G v) ∧
      2*(∑ v∈A,bareDegree G v)≤45+∑ v∈A,bareContacts G H v := by
  intro A
  have xk : x∈T∩H := mem_inter.mpr ⟨xt,xh⟩
  have size : A.card=3 := by rw [show A=(T∩H).erase x from rfl,card_erase_of_mem xk,four]
  have pt (v) (hv : v∈A) : 2*bareDegree G v≤15+bareContacts G H v := by
    have := grade_budget c hH ha cut (mem_inter.mp (mem_erase.mp hv).2).2
    have := ManyHigh.bare_row_cut (G:=G) (H:=H) v
    omega
  have floor : 63≤effective G T := effective_floor_at_local_ten c.fourFree c.no14 ind
    (ordinary_local_of_maximum_independent ind (ts.trans ha.symm)) ts
  have raw := bareDegree_sum_eq_effective_add_excess ind
  change (∑ v∈T,bareDegree G v)=effective G T+excess G T at raw
  have split := sum_sdiff (f:=bareDegree G) (show T∩H⊆T from inter_subset_left)
  rw [sdiff_inter_self_left,←sum_erase_add _ _ xk,gx] at split
  have low := sum_le_sum (s:=T \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at low
  have := card_sdiff_add_card_inter T H
  have cap := sum_le_sum pt
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,size] at cap
  exact ⟨by unfold A; omega,by omega⟩

theorem selected_grade_eq (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=10)
    (cut : SixSpokesAboveEight G) (ind : G.IsIndepSet T) (ts : T.card=10) (four : (T∩H).card=4)
    (xh : x∈H) (xt : x∈T) (gx : bareDegree G x=10) :
    let A := (T∩H).erase x
    (∑ v∈A,bareContacts G H v)=9 → (∑ v∈A,bareDegree G v)=27 →
    (∀ v∈A,2≤bareContacts G H v) → ∀ v∈A,bareContacts G H v=3 ∧ bareDegree G v=9 := by
  intro A
  have xk : x∈T∩H := mem_inter.mpr ⟨xt,xh⟩
  have size : A.card=3 := by rw [show A=(T∩H).erase x from rfl,card_erase_of_mem xk,four]
  have pt (v) (hv : v∈A) : 2*bareDegree G v≤15+bareContacts G H v := by
    have := grade_budget c hH ha cut (mem_inter.mp (mem_erase.mp hv).2).2
    have := ManyHigh.bare_row_cut (G:=G) (H:=H) v
    omega
  intro ds gs lower
  have lb (v) (hv : v∈A) : 3≤bareContacts G H v := by
    have small := sum_le_sum (s:=A.erase v) (fun z hz => pt z (mem_erase.mp hz).2)
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hv,size] at small
    have := sum_erase_add A (bareDegree G) hv
    have := sum_erase_add A (bareContacts G H) hv
    have := lower v hv
    have := pt v hv
    omega
  intro v hv
  have few := sum_le_sum (s:=A.erase v) (fun z hz => lb z (mem_erase.mp hz).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv,size] at few
  have small := sum_le_sum (s:=A.erase v) (fun z hz => pt z (mem_erase.mp hz).2)
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hv,size] at small
  have := sum_erase_add A (bareDegree G) hv
  have := sum_erase_add A (bareContacts G H) hv
  have := lb v hv
  have := pt v hv
  omega

#print axioms selected_grade_bounds
#print axioms selected_grade_eq
end Erdos151.Order67.TenSlack
