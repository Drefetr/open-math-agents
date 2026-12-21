import order67_lean.master.StarDefect20
import order67_lean.master.DropBound
import Batteries.Tactic.OpenPrivate

/-! When q vertices are removed, every lost edge counted twice by
their degrees lies inside the removed set. For q at most three this
caps the extra cost at zero, one or three, respectively. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open private internal_pairs from order67_lean.master.DropBound
variable {R S : Set67}

theorem part_cost22 (Q : Host) (sub : ∀ i, S i → R i) :
    2 * mass Q (diff R S) R ≤ 2 * (edges (cut Q R) - edges (cut Q S)) +
      (count (diff R S) : Int) * ((count (diff R S) : Int) - 1) := by
  let T := diff R S
  have a := part_mass Q sub R
  have b := part_mass Q sub S
  have c := part_mass Q sub T
  rw [mass_eq, mass_symm Q S R] at a
  rw [mass_eq] at b
  rw [mass_symm Q R T,mass_symm Q S T] at c
  have := internal_pairs Q T
  unfold T at *
  omega

theorem deficit22 {p M E H w q : Int}
    (hp : 6 ≤ p) (hm : M ≤ 73) (hh : M+H ≤ 5*p+69)
    (q0 : 0 ≤ q) (lo : 65 ≤ E) (le : E ≤ M)
    (few : 4 ≤ w) (price : 4*(21-q)-E ≤ 2*w+1)
    (paid : p*w + q*(p-1) ≤ H + 2*(M-E))
    (lost : 2*(p*w + q*(p-1)) ≤ 2*H + 2*(M-E) + q*(q-1)) : False := by
  have pos : 0 ≤ w+q-5 := by omega
  have h := Int.mul_le_mul_of_nonneg_right hp pos
  rw [Int.mul_sub p, Int.mul_add p, Int.mul_comm p 5] at h
  rw [Int.mul_sub, Int.mul_one, Int.mul_comm q p] at paid lost
  have cases : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

end Erdos151.Order67.Master.SmallStar
