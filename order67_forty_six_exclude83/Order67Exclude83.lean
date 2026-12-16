import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Order67Exclude83

theorem p_gt_three_a (a b f g p : Nat)
    (hcount : a + b + f + g = 21)
    (hdeg : 8*a + 9*b + 10*f + 11*g = 188)
    (hpLow : 12*a + 4*b ≤ 37 + 3*p)
    (hpCap : 2*p ≤ 5*a + 4*b) :
    3*a < p := by
  omega

theorem exclude83_capped (a b f g p D U : Nat)
    (hcount : a + b + f + g = 21)
    (hdeg : 8*a + 9*b + 10*f + 11*g = 188)
    (hg : g = 0)
    (hpLow : 12*a + 4*b ≤ 37 + 3*p)
    (hpCap : 2*p ≤ 5*a + 4*b)
    (hD : D + 16 + 8*f + 19*g ≤ 11*a + 3*b)
    (hlocal : 420 + 20*b ≤ 5*D + 3*U)
    (hcov : U + 5*(29*a + 33*b + 38*f + 41*g) ≤ 3595) :
    False := by
  omega

theorem coverage_sum {ι : Type} (B : Finset ι) (k c s : ι → Nat)
    (mark88 : ι → Prop) [DecidablePred mark88] (E p88 : Nat)
    (card : B.card = 46) (ksum : (∑ y ∈ B, k y) = E)
    (p88eq : (B.filter mark88).card = p88)
    (row : ∀ y ∈ B, 5*c y - s y ≤
      35*k y + 15 - (if mark88 y then 5 else 0)) :
    (∑ y ∈ B, (5*c y - s y)) ≤ 5*(7*E + 138) - 5*p88 := by
  let f : ι → Nat := fun y => 35*k y + 15
  let g : ι → Nat := fun y => if mark88 y then 5 else 0
  have hsum_le : (∑ y ∈ B, (5*c y - s y)) ≤
      ∑ y ∈ B, (f y - g y) :=
    Finset.sum_le_sum fun y hy => row y hy
  have h1 : (∑ y ∈ B, f y) = 35*E + 15*46 := by
    have hf : (∑ y ∈ B, f y) = (∑ y ∈ B, 35*k y) + ∑ y ∈ B, (15:Nat) := by
      simp only [f, Finset.sum_add_distrib]
    rw [hf]
    have hk : (∑ y ∈ B, 35*k y) = 35*E := by
      rw [← Finset.mul_sum, ksum]
    have hconst : (∑ y ∈ B, (15:Nat)) = 15*46 := by
      rw [Finset.sum_const, card]
      simp
    rw [hk, hconst]
  have h2 : (∑ y ∈ B, g y) = 5*p88 := by
    have hg : g = fun y => if mark88 y then (5:Nat) else 0 := rfl
    rw [hg]
    change (∑ y ∈ B, (if mark88 y then (5:Nat) else 0)) = 5*p88
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, p88eq]
    simp [Nat.mul_comm]
  have hfg : ∀ y ∈ B, f y = (f y - g y) + g y := by
    intro y hy
    have hg5 : g y ≤ 5 := by simp [g]; split_ifs <;> omega
    have hf15 : 15 ≤ f y := by simp [f]
    omega
  have hsum_eq : (∑ y ∈ B, f y) =
      (∑ y ∈ B, (f y - g y)) + ∑ y ∈ B, g y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hfg
  have hsum : (∑ y ∈ B, (f y - g y)) = 35*E + 15*46 - 5*p88 := by
    omega
  have hE : 35*E + 15*46 = 5*(7*E + 138) := by omega
  omega

#print axioms p_gt_three_a
#print axioms exclude83_capped
#print axioms coverage_sum
end Order67Exclude83
