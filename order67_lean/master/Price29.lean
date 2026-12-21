import order67_lean.master.SmallPrice20Chart

/-! In orders 28 and 29 a nine receives eighteen units from each neighbour
of degree at least eleven. -/
namespace Erdos151.Order67.Master.PriceSmall
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {v : V}

private def gift (d e : Nat) : Int :=
  if d = 9 ∧ 11 ≤ e then 18 else if 11 ≤ d ∧ e = 9 then -18 else 0

noncomputable def credit (Q : Host) (v : V) : Int :=
  neighbours Q (fun w => gift (degree Q v) (degree Q w)) v

theorem credit_sum (Q : Host) : total (credit Q) = 0 := by
  let f := fun v w => keep (Q.adj v w) (gift (degree Q v) (degree Q w))
  have eq : total (fun v => total (f v)) + total (fun w => total (fun v => f v w)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro v
    rw [← total_add, ← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simp only [f,keep,if_pos e,if_pos (Q.symm e),gift]
      split <;> split <;> (try split) <;> (try split) <;> omega
    have ne : ¬ Q.adj w v := fun a => e (Q.symm a)
    simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun v => total (f v)) = 0
  omega

theorem credit_none (d : degree Q v = 8 ∨ degree Q v = 10) : credit Q v = 0 := by
  rcases d with h|h <;> simp [credit,gift,h,neighbours,keep]

theorem credit_nine (d : degree Q v = 9) :
    0 ≤ credit Q v ∧ (∀ i, Q.adj v i → credit Q v < 18 → degree Q i ≤ 10) := by
  let S : Set67 := fun i => Q.adj v i ∧ 11 ≤ degree Q i
  have eq : credit Q v = (count S : Int) * 18 := by
    rw [← total_keep]
    unfold credit neighbours
    apply total_congr
    intro i
    by_cases e : Q.adj v i <;> simp [S,e,keep,gift,d]
  refine ⟨by omega,fun i e h => ?_⟩
  by_cases hi : 11 ≤ degree Q i
  · have le := count_mono (S := fun j => j = i) (T := S)
      (fun _ he => he.symm ▸ (show S i from ⟨e,hi⟩))
    rw [count_singleton] at le
    omega
  omega

theorem high29 (d : 11 ≤ degree Q v) :
    72 ≤ 100 * ((degree Q v : Int) - 8) + adjustment Q v + credit Q v := by
  have bd : (degree Q v : Int) * (-18) ≤ adjustment Q v + credit Q v := by
    unfold adjustment credit
    rw [← neighbours_const,← neighbours_add]
    apply neighbours_le
    intro i _
    have dark : degree Q v ≠ 8 := by omega
    have dn : degree Q v ≠ 9 := by omega
    by_cases s : degree Q i = 8
    · have low (p j : Nat) : price p j ≤ 18 := by unfold price; split <;> omega
      simp [share,oriented,dark,s,gift,dn]
      have := low (joint Q v i (fun _ => True)) (joint Q v i (fun z => degree Q z ≠ 8))
      omega
    simp [share,oriented,dark,s,gift,dn,d]
    split <;> omega
  omega

end Erdos151.Order67.Master.PriceSmall
