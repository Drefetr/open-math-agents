import Order67ThirteenHighTenExteriorPivotFullLedgerTerra

/-! Exact simplified pivot charges when all row contacts are at most three. -/
namespace Erdos151.Order67.RankTenJoint
open Finset
open scoped Classical

theorem eight_thin_row_charge_sums {P : Finset (Fin 67)} (d : Fin 67 → Nat) {y : Fin 67} {t : Nat}
    (hy : y∈P) (hy2 : d y≤2) (hThin : ∀ q∈P, d q≤3) (ht : t≤3) :
    let n := (P.filter fun q => d q=3).card
    (∑ q∈P.erase y,(d q-2))=n ∧
      (∑ q∈P.erase y,(d q-2-(if d q+t≤5 then 1 else 0))) = (if t=3 then n else 0) := by
  intro n
  have hy3 : d y≠3 := by omega
  have hFilt : (P.erase y).filter (fun q => d q=3)=P.filter (fun q => d q=3) := by
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,hq⟩,h3⟩
      exact ⟨hq,h3⟩
    · rintro ⟨hq,h3⟩
      exact ⟨⟨fun h => hy3 (h ▸ h3),hq⟩,h3⟩
  have hCount : (∑ q∈P.erase y,if d q=3 then 1 else 0)=n := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,hFilt]
  have hp (q : Fin 67) (hq : q∈P.erase y) :
      d q-2=(if d q=3 then 1 else 0) := by
    have hh := hThin q (mem_erase.mp hq).2
    split <;> omega
  have hs : (∑ q∈P.erase y,(d q-2))=n := by
    rw [sum_congr rfl hp,hCount]
  refine ⟨hs,?_⟩
  by_cases ht3 : t=3
  · simp only [if_pos ht3]
    have hp3 (q : Fin 67) (hq : q∈P.erase y) :
        d q-2-(if d q+t≤5 then 1 else 0)=(if d q=3 then 1 else 0) := by
      have hh := hThin q (mem_erase.mp hq).2
      split <;> split <;> omega
    rw [sum_congr rfl hp3,hCount]
  · simp only [if_neg ht3]
    apply sum_eq_zero
    intro q hq
    have hh := hThin q (mem_erase.mp hq).2
    have hcond : d q+t≤5 := by omega
    simp only [if_pos hcond]
    omega

#print axioms eight_thin_row_charge_sums
end Erdos151.Order67.RankTenJoint
