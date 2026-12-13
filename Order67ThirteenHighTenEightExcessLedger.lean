import Order67ThirteenHighTenEightNeighbourContacts

/-! The two units of row slack in an eight-neighbour pivot leave only contacts one, two and four. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem eight_row_slack_ledger {P : Finset (Fin 67)} (d u : Fin 67 → Nat)
    (hP : P.card=8) (hd : ∀ y∈P, 1≤d y ∧ d y≤5)
    (hCap : ∀ y∈P, 2*u y≤26+d y)
    (hOdd : ∀ y∈P, (d y=3 → 2*u y≤26) ∧ (d y=5 → 2*u y≤28))
    (hSum : 228≤∑ y∈P,2*u y) (hD : (∑ y∈P,d y)≤22) :
    let i := (P.filter fun y => d y=1).card
    let k := (P.filter fun y => d y=4).card
    (∀ y∈P, d y=1 ∨ d y=2 ∨ d y=4) ∧
    (∀ y∈P, 26+d y≤2*u y+2) ∧ i≤2 ∧ 2≤k ∧ 2*k≤6+i := by
  intro i k
  let slack (y : Fin 67) := 26+d y-2*u y
  have hPoint (y : Fin 67) (hy : y∈P) : slack y+2*u y=26+d y := Nat.sub_add_cancel (hCap y hy)
  have hEq := sum_congr rfl hPoint
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hP] at hEq
  have hShort : (∑ y∈P,slack y)≤2 := by omega
  have each (y : Fin 67) (hy : y∈P) : 26+d y≤2*u y+2 := by
    have hp := single_le_sum (f:=slack) (fun _ _ => Nat.zero_le _) hy
    have he := hPoint y hy
    omega
  have casesD (y : Fin 67) (hy : y∈P) : d y=1 ∨ d y=2 ∨ d y=4 := by
    have hr := each y hy
    obtain ⟨h1,h5⟩ := hd y hy
    obtain ⟨h3,hfive⟩ := hOdd y hy
    omega
  have hOne : (∑ y∈P,(if d y=1 then 1 else 0))=i := by rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  have hFour : (∑ y∈P,(if d y=4 then 2 else 0))=k*2 := by rw [←sum_filter,sum_const,smul_eq_mul]
  have hOneSlack (y : Fin 67) (hy : y∈P) : (if d y=1 then 1 else 0) ≤ slack y := by
    have he := hPoint y hy
    split <;> omega
  have hI := sum_le_sum hOneSlack
  rw [hOne] at hI
  have hIds (y : Fin 67) (hy : y∈P) :
      d y+(if d y=1 then 1 else 0)=2+(if d y=4 then 2 else 0) := by
    rcases casesD y hy with h|h|h <;> simp [h]
  have hh := sum_congr rfl hIds
  simp only [sum_add_distrib,hOne,hFour,sum_const,smul_eq_mul,hP] at hh
  exact ⟨casesD,each,by omega,by omega,by omega⟩

theorem eight_row_grade_ledger_impossible {P : Finset (Fin 67)} (d b : Fin 67 → Nat)
    (hP : P.card=8) (hG : (∑ y∈P,(b y-5))=27)
    (casesD : ∀ y∈P, d y=1 ∨ d y=2 ∨ d y=4)
    (cap : ∀ y∈P, (d y=1 → b y≤8) ∧ (d y=4 → b y≤9))
    (hI : (P.filter fun y => d y=1).card≤2) (hK : 2≤(P.filter fun y => d y=4).card)
    (hD : 2*(P.filter fun y => d y=4).card≤6+(P.filter fun y => d y=1).card)
    (hProbe : ∀ y∈P, d y=2 → 8≤b y → b y+(P.filter fun q => d q=4).card≤10) : False := by
  let i := (P.filter fun y => d y=1).card
  let k := (P.filter fun y => d y=4).card
  change i≤2 at hI
  change 2≤k at hK
  change 2*k≤6+i at hD
  have hone : (∑ y∈P,(if d y=1 then 1 else 0))=i := by rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  by_cases he : k=2
  · have hFour : (∑ y∈P,(if d y=4 then 1 else 0))=k := by rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    have hh (y : Fin 67) (hy : y∈P) : b y-5≤3+(if d y=4 then 1 else 0) := by
      obtain ⟨h1,h4⟩ := cap y hy
      have ht : d y=2 → 8≤b y → b y+k≤10 := hProbe y hy
      rcases casesD y hy with h|h|h <;> simp [h] <;> omega
    have H := sum_le_sum hh
    simp only [sum_add_distrib,hFour,sum_const,smul_eq_mul,hP,hG] at H
    omega
  · have hFour : (∑ y∈P,(if d y=4 then 2 else 0))=k*2 := by rw [←sum_filter,sum_const,smul_eq_mul]
    have hh (y : Fin 67) (hy : y∈P) : b y-5≤2+(if d y=1 then 1 else 0)+(if d y=4 then 2 else 0) := by
      obtain ⟨h1,h4⟩ := cap y hy
      have ht : d y=2 → 8≤b y → b y+k≤10 := hProbe y hy
      rcases casesD y hy with h|h|h <;> simp [h] <;> omega
    have H := sum_le_sum hh
    simp only [sum_add_distrib,hone,hFour,sum_const,smul_eq_mul,hP,hG] at H
    omega

#print axioms eight_row_slack_ledger
#print axioms eight_row_grade_ledger_impossible
end Erdos151.Order67.RankTenJoint