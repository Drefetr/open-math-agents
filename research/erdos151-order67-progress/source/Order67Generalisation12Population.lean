import Order67Generalisation12CompactStages
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Sum the certified local rows using the actual number of high vertices. -/
namespace Erdos151.Order67.G12
open Finset
open scoped BigOperators Classical

theorem population_bound_of_scans {A : Stage} {lo hi ceiling : Int}
    (rowScan : scan A lo hi = true) (countScan : highScan A lo hi ceiling = true)
    (d b k t : Fin A.n → Nat) (z : Fin A.n → Int)
    (legal : ∀ v, d v ≤ A.s ∧ b v ≤ d v ∧ k v ≤ d v - b v ∧ t v ≤ b v ∧
      scoresAt A (d v) (b v) (k v) (t v) = some (z v))
    (cap : (univ.filter fun v => 6 ≤ b v).card ≤ A.K) :
    let H := (univ.filter fun v => 6 ≤ b v).card
    (∑ v, z v) + 400 * (H:Int) * ((H:Int)-1) * (A.c + A.g) ≤ ceiling := by
  classical
  let P := univ.filter fun v => 6 ≤ b v
  let Q := univ \ P
  have hh := sum_le_sum (s := P) (g := fun _ => hi) (fun v hv => by
    obtain ⟨hd,hb,hk,ht,hz⟩ := legal v
    have hp : 6 ≤ b v := (mem_filter.mp hv).2
    simpa [show ¬ b v < 6 by omega] using score_bound_of_scan rowScan hd hb hk ht hz)
  have hl := sum_le_sum (s := Q) (g := fun _ => lo) (fun v hv => by
    obtain ⟨hd,hb,hk,ht,hz⟩ := legal v
    have hp := (mem_sdiff.mp hv).2
    have hb6 : b v < 6 := by
      by_contra! h
      exact hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    simpa [hb6] using score_bound_of_scan rowScan hd hb hk ht hz)
  have hsum := sum_sdiff (subset_univ P) (f := z)
  have hq : Q.card + P.card = A.n := by
    simpa [Q] using card_sdiff_add_card_eq_card (subset_univ P)
  have hqi : (Q.card : Int) + (P.card : Int) = (A.n : Int) := by exact_mod_cast hq
  have qeq : (Q.card : Int) = (A.n : Int) - (P.card : Int) := by omega
  have total := add_le_add hl hh
  change (∑ v ∈ Q, z v) + (∑ v ∈ P, z v) = ∑ v, z v at hsum
  rw [hsum] at total
  simp only [sum_const,nsmul_eq_mul,qeq] at total
  have hscore := global_bound_of_scan countScan cap
  change _ ≤ ceiling
  calc
    _ ≤ ((A.n:Int)-(P.card:Int))*lo+(P.card:Int)*hi +
        400*(P.card:Int)*((P.card:Int)-1)*(A.c+A.g) := add_le_add_left total _
    _ ≤ ceiling := hscore

theorem no_nonnegative_population_of_main_stage {A : Stage}
    (stage : A = firstStage ∨ A = fourteenStage ∨ A = fifteenStage)
    (d b k t : Fin A.n → Nat) (z : Fin A.n → Int)
    (legal : ∀ v, d v ≤ A.s ∧ b v ≤ d v ∧ k v ≤ d v - b v ∧ t v ≤ b v ∧
      scoresAt A (d v) (b v) (k v) (t v) = some (z v))
    (cap : (univ.filter fun v => 6 ≤ b v).card ≤ A.K)
    (count : let H := (univ.filter fun v => 6 ≤ b v).card
             0 ≤ (∑ v, z v) + 400 * (H:Int) * ((H:Int)-1) * (A.c + A.g)) : False := by
  rcases stage with rfl | rfl | rfl
  · have h := population_bound_of_scans first_stage_rows first_stage_highs d b k t z legal cap
    dsimp only at count h
    omega
  · have h := population_bound_of_scans fourteen_stage_rows fourteen_stage_highs d b k t z legal cap
    dsimp only at count h
    omega
  · have h := population_bound_of_scans fifteen_stage_rows fifteen_stage_highs d b k t z legal cap
    dsimp only at count h
    omega

#print axioms population_bound_of_scans
#print axioms no_nonnegative_population_of_main_stage
end Erdos151.Order67.G12