import Order67G11CoreEightTransfer

/-! In a triangle with a high vertex and two light vertices, suppose
just one high-light edge has codegree four. Its light endpoint pays if
the third edge has codegree three. Otherwise the opposite light vertex pays. -/
namespace Erdos151.Order67.G11Core.Eight
open Finset SimpleGraph Excess Six
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

noncomputable def want (Q : SimpleGraph (Fin n)) (v x y : Fin n) : Nat :=
  if mark Q x = false ∧ cd Q v x = 4 ∧ Q.Adj x y ∧ mark Q y = false ∧ cd Q v y ≠ 4
  then 1 else 0

noncomputable def give (Q : SimpleGraph (Fin n)) (v x y : Fin n) : Nat :=
  if mark Q x = false then unitCost Q v x y else 0

theorem one_pair {x y : Fin n} (vx : Q.Adj v x) (vy : Q.Adj v y) :
    want Q v x y + want Q v y x ≤ give Q v x y + give Q v y x := by
  have step {s t : Fin n} (vs : Q.Adj v s) (vt : Q.Adj v t) (need : 0 < want Q v s t) :
      1 ≤ give Q v s t + give Q v t s := by
    simp only [want] at need
    split at need
    next h =>
      obtain ⟨u,p,e,w,q⟩ := h
      by_cases d : cd Q s t = 3
      · exact Nat.le_add_right_of_le (show 1 ≤ give Q v s t by
          simp [give,unitCost,u,w,vt,e,(cd_symm Q _ _).trans p,d])
      · have eq : cd Q t s ≠ 3 := fun r => d ((cd_symm Q _ _).trans r)
        have neq : cd Q t v ≠ 4 := fun r => q ((cd_symm Q _ _).trans r)
        exact Nat.le_add_left_of_le (show 1 ≤ give Q v t s by
          simp [give,unitCost,w,u,vs,e.symm,neq,eq])
    next => omega
  by_cases pos : 0 < want Q v x y
  · have := step vx vy pos
    unfold want at *
    split_ifs at * <;> grind
  by_cases r : 0 < want Q v y x
  · have := step vy vx r
    have up : want Q v y x ≤ 1 := by unfold want; split <;> omega
    omega
  omega

theorem claim_sum (ch : Chart Q v m) :
    ((List.finRange m).map (claim (adj ch) (tags ch))).sum =
      ∑ i, ∑ j, want Q v (ch.f i) (ch.f j) := by
  rw [← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange]
  apply sum_congr rfl
  intro i _
  simp only [claim,tags,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,adeg]
  split
  next h =>
    rw [count_eq,card_filter]
    exact sum_congr rfl fun j _ => by simp [want,h.1,h.2,aedge,and_assoc]
  next h =>
    exact (sum_eq_zero fun j _ => if_neg (fun t => h ⟨t.1,t.2.1⟩)).symm

theorem paid_high (ch : Chart Q v m) (hv : mark Q v = true) :
    ((List.finRange m).map (claim (adj ch) (tags ch))).sum ≤
      ∑ x ∈ active Q, paid Q v x := by
  have transfer (i : Fin m) : paid Q v (ch.f i) = ∑ j, give Q v (ch.f i) (ch.f j) := by
    simp only [paid,ch.adj,hv,true_and]
    split
    next h =>
      rw [← chart_sum ch (unitCost Q v (ch.f i)) (fun x out => if_neg (fun e => out e.1))]
      simp [give,h]
    next h => simp [give,h]
  rw [claim_sum,←chart_sum ch (paid Q v) (fun x h => if_neg (fun t => h t.1))]
  simp_rw [transfer]
  have pair := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    one_pair (ch.adj i) (ch.adj j)
  simp only [sum_add_distrib] at pair
  have flip (f : Fin n → Fin n → Nat) : (∑ i, ∑ j, f (ch.f j) (ch.f i)) =
      ∑ i, ∑ j, f (ch.f i) (ch.f j) := sum_comm
  rw [flip (want Q v),flip (give Q v)] at pair
  omega

#print axioms paid_high
end Erdos151.Order67.G11Core.Eight
