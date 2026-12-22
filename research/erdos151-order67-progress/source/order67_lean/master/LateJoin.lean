import order67_lean.master.LateStar

/-! Two disjoint directed paths with crossed endpoints close to a
single directed cycle. Oddness therefore forbids an even total. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch

theorem joinImpossible {Q : Host} {a : Choice} {m n : Nat} {A B : Nat → V × V}
    (h : Fits Q a) (o : OddCycles Q a) (pm : 0 < m) (pn : 0 < n) (even : (m+n)%2 = 0)
    (injA : ∀ i j, i < m → j < m → A i = A j → i = j)
    (injB : ∀ i j, i < n → j < n → B i = B j → i = j)
    (dis : ∀ i j, i < m → j < n → A i ≠ B j)
    (aa : ∀ i, i+1 < m → Arc Q a (A i) (A (i+1)))
    (ab : Arc Q a (A (m-1)) (B 0))
    (bb : ∀ j, j+1 < n → Arc Q a (B j) (B (j+1)))
    (ba : Arc Q a (B (n-1)) (A 0)) : False := by
  let k := m+n-1
  have len : k+1 = m+n := by unfold k; omega
  let f := fun i : Fin (k+1) => if i.val < m then A i.val else B (i.val-m)
  refine o h.1 h.2.1 h.2.2 (f := f) ⟨?_,?_⟩ (by omega)
  · intro i j eq
    apply Fin.ext
    unfold f at eq
    split at eq <;> split at eq
    · exact injA _ _ (by omega) (by omega) eq
    · exact (dis _ _ (by omega) (by omega) eq).elim
    · exact (dis _ _ (by omega) (by omega) eq.symm).elim
    · have := injB _ _ (by omega) (by omega) eq
      omega
  intro i
  change Arc Q a (f i) (f (i+1))
  unfold f
  rw [Fin.val_add_one]
  have index : i = Fin.last k ↔ i.val = k := Fin.ext_iff
  simp only [index]
  by_cases first : i.val + 1 < m
  · simpa only [if_neg (by omega : i.val ≠ k),if_pos first,
      if_pos (show i.val < m by omega)] using aa i.val first
  by_cases lastA : i.val < m
  · simp only [if_neg (by omega : i.val ≠ k),if_neg first,if_pos lastA]
    rw [show i.val + 1 - m = 0 by omega,show i.val = m-1 by omega]
    exact ab
  by_cases last : i.val = k
  · simp only [if_neg lastA,if_pos last,if_pos pm]
    rw [show i.val - m = n-1 by omega]
    exact ba
  simp only [if_neg lastA,if_neg last,if_neg first]
  rw [show i.val + 1 - m = i.val-m+1 by omega]
  exact bb _ (by omega)

end Erdos151.Order67.Master.Orbit
