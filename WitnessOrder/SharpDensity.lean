import WitnessOrder.SharpReceipts

/-!
# Two density estimates from the same response family

For at most 109 edges, the uniform fee one or two gives
8 times the supported order at most 11 times the excess.
With at most 107 edges and maximum degree eleven, charge seven
or nine per client. When a light vertex gets only 23, five nines
each contribute a further eight units after scaling the sum by three.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}

def strongReceived (Q : SimpleGraph (Fin n)) (x : Fin n) :=
  if Q.degree x = 8 then ∑ y ∈ sources Q (Q.neighborFinset x), strongFee Q y else 0

theorem total_price (Q : SimpleGraph (Fin n)) (value : Fin n → ℕ) :
    (∑ x ∈ sites Q, if Q.degree x = 8 then
      ∑ y ∈ sources Q (Q.neighborFinset x), value y else 0) =
    ∑ y ∈ sites Q, if 10 ≤ Q.degree y then (clients Q y).card * value y else 0 := by
  let receipt x := if Q.degree x = 8 then
    ∑ y ∈ sources Q (Q.neighborFinset x), value y else 0
  let expense y := if 10 ≤ Q.degree y then (clients Q y).card * value y else 0
  change (∑ x ∈ sites Q, receipt x) = ∑ y ∈ sites Q, expense y
  let f := fun x y => if Q.degree x = 8 ∧ y ∈ sources Q (Q.neighborFinset x)
    then value y else 0
  have row (x) : receipt x = ∑ y ∈ sites Q, f x y := by
    unfold f receipt
    split
    next eq =>
      simp only [eq,true_and,← sum_filter]
      rw [filter_mem_eq_inter,inter_eq_right.mpr
        ((source_inside Q _).trans (neighbors_in Q x))]
    next ne => simp [ne]
  have col (y) : expense y = ∑ x ∈ sites Q, f x y := by
    unfold f expense
    simp_rw [charge_iff]
    split
    next up =>
      simp only [up,true_and,← sum_filter]
      have sub : clients Q y ⊆ sites Q :=
        (clients_sub Q y).trans ((filter_subset _ _).trans (neighbors_in Q _))
      rw [filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
    next ne => simp [ne]
  simp_rw [row,col]
  exact sum_comm


theorem total_strong (Q : SimpleGraph (Fin n)) :
    ∑ x ∈ sites Q, strongReceived Q x = ∑ y ∈ sites Q, strongDebit Q y :=
  total_price Q (strongFee Q)

def sharpReceived (Q : SimpleGraph (Fin n)) (x : Fin n) :=
  if Q.degree x = 8 then ∑ y ∈ sources Q (Q.neighborFinset x), sharpFee Q y else 0

def sharpDebit (Q : SimpleGraph (Fin n)) (y : Fin n) :=
  if 10 ≤ Q.degree y then (clients Q y).card * sharpFee Q y else 0

theorem total_sharp (Q : SimpleGraph (Fin n)) :
    ∑ x ∈ sites Q, sharpReceived Q x = ∑ y ∈ sites Q, sharpDebit Q y :=
  total_price Q (sharpFee Q)

variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem strong_receipt (k : R.CliqueFree 4) (m : Minimal R)
    (da : R.degree a = 8) (surv : Survives R (R.neighborFinset a)) :
    4 ≤ ∑ y ∈ sources R (R.neighborFinset a), strongFee R y := by
  let S := sources R (R.neighborFinset a)
  by_cases b : ∀ y ∈ S, R.degree y ≤ 10
  · have u := four_sources k m da b surv
    have low := sum_le_sum (s := S) fun i _ => show 1 ≤ strongFee R i by
      unfold strongFee
      split <;> decide
    rw [sum_const,smul_eq_mul,mul_one] at low
    exact u.trans low
  push Not at b
  obtain ⟨y,hy,big⟩ := b
  have low (i) (_ : i ∈ S) : fee R i ≤ 2 * strongFee R i := by
    unfold fee strongFee
    split <;> decide
  have strict := sum_lt_sum low ⟨y,hy,by simp [fee,strongFee,show R.degree y ≠ 10 by omega]⟩
  rw [← mul_sum] at strict
  have six := eight_charge k m da surv
  unfold S at strict
  omega

theorem ratio_eleven (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 15) (thin : Thin R)
    (small : R.edgeFinset.card ≤ 109) : 8 * (order R : ℤ) ≤ 11 * exc R := by
  have ok := responds67 k m top
  have point (i) (hi : i ∈ sites R) :
      2*strongDebit R i + 8 ≤ 11*wt R i + 2*strongReceived R i := by
    by_cases dx : R.degree i = 8
    · have b := strong_receipt k m dx (eight_survives k m thin dx (ok i))
      simp [strongDebit,strongReceived,dx,wt]
      omega
    have := minimum k m hi
    have := strong_debit k m (ok i) small (by omega) (top i hi)
    omega
  have p := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,smul_eq_mul,sites_card,total_strong] at p
  have e := total_load k m
  unfold load at e
  rw [exc,Relabel.mass_size]
  omega

theorem sharp_sum (R : SimpleGraph (Fin 67)) {b h l : ℕ}
    (point : ∀ i ∈ sites R,
      3*sharpDebit R i + b + h*(if R.degree i = 9 then 1 else 0) ≤
        l*wt R i + 3*sharpReceived R i) :
    b*order R + h*(nines R).card ≤ l*load R (sites R) := by
  have p := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    sites_card,total_sharp] at p
  rw [mul_comm b]
  unfold nines load
  omega

theorem ratio_thirteen (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 11) (thin : Thin R)
    (small : R.edgeFinset.card ≤ 107) :
    24 * (order R : ℤ) ≤ 26 * exc R ∨ 69 * (order R : ℤ) + 40 ≤ 77 * exc R := by
  have ok := responds67 k m fun i hi => (top _ hi).trans (by decide)
  have e := total_load k m
  have point (i) (hi : i ∈ sites R) :
      3*sharpDebit R i + (if 5 ≤ (nines R).card then 69 else 72) +
        (if 5 ≤ (nines R).card then 8 else 0)*(if R.degree i = 9 then 1 else 0) ≤
      (if 5 ≤ (nines R).card then 77 else 78)*wt R i + 3*sharpReceived R i := by
    by_cases dx : R.degree i = 8
    · have b := sharp_eight_charge k m dx top small ((ok i).outcomes k m)
        (eight_survives k m thin dx (ok i))
      simp [sharpDebit,sharpReceived,dx,wt]
      split at b <;> split_ifs <;> omega
    have a := minimum k m hi
    have lim := top i hi
    have ten (eq : R.degree i = 10) := ten_four_clients k m (ok i) eq small
    have eleven := (middle_clients k m (ok i) (by omega)).1
    unfold sharpDebit sharpFee wt
    rcases show R.degree i = 9 ∨ R.degree i = 10 ∨ R.degree i = 11 by omega with d|d|d
    · simp [d]; split <;> omega
    · have := ten d
      simp [d]; split <;> omega
    · have := eleven d
      simp [d]; split <;> omega
  have h := sharp_sum R point
  rw [exc,Relabel.mass_size]
  split_ifs at h <;> omega

end
end Erdos151.GeneralLower.Order27
