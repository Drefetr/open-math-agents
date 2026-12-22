import Order67G11ZeroTotal
import Order67G11ZeroCert

/-! Interpreting the exceptions that remain after summing the local
prices. Both exception types have six distinct labelled vertices. -/
namespace Erdos151.Order67.G11.ZeroCover
open Finset G11Core.Nine

variable {n : Nat} {D : Data n} {g : Link n}

def Residue (D : Data n) (g : Link n) : Prop :=
  n = 6 ∧ ∃ p : Six ↪ Fin n,
    (∀ i j : Six, (g (p i) (p j) = true ↔ i.val/2 ≠ j.val/2)) ∨
    (∀ i j : Six, i ≠ j → i.val/3 = j.val/3 →
      g (p i) (p j) = true ∧ (D.supports (p i,p j)).Nonempty)

private theorem saved {c mask key : Nat} (ok : special n c mask key = true)
    (cover : D.Covered mask) : Residue D (adj n c) := by
  simp only [special,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨rfl,inj⟩,res⟩ := ok
  have hit : Function.Injective (src (m:=6) key) := by
    intro i j eq
    have h := List.all_eq_true.mp (List.all_eq_true.mp inj i (List.mem_finRange _))
      j (List.mem_finRange _)
    simpa [eq] using h
  refine ⟨rfl,⟨_,hit⟩,?_⟩
  rcases Bool.or_eq_true_iff.mp res with oct | pair
  · left
    intro i j
    have h := List.all_eq_true.mp (List.all_eq_true.mp oct i (List.mem_finRange _))
      j (List.mem_finRange _)
    change adj 6 c (src key i) (src key j) = true ↔ _
    exact (Bool.eq_iff_iff.mp (beq_iff_eq.mp h)).trans decide_eq_true_iff
  · right
    intro i j ne side
    have h := List.all_eq_true.mp (List.all_eq_true.mp pair i (List.mem_finRange _))
      j (List.mem_finRange _)
    have hx : adj 6 c (src key i) (src key j) = true ∧
        atBit mask (src key i) (src key j) = true := by
      simpa [ne,side] using h
    exact ⟨hx.1,cover _ _ hx.2⟩

theorem residue_of_entry (e : Entry n) (pass : e.passes = true)
    (small : n ≤ 9) (v : D.Valid (adj n e.code))
    (cost : ∑ y ∈ D.S, D.cost y ≤ 2*n-5) : Residue D (adj n e.code) := by
  obtain ⟨check,ok⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨mask,mem,h⟩ := Data.apply_check check small v cost
  obtain ⟨⟨t,k⟩,hk,rfl⟩ := List.mem_map.mp mem
  exact saved (key:=k) (List.all_eq_true.mp ok (t,k) hk) h

#print axioms residue_of_entry
end Erdos151.Order67.G11.ZeroCover
