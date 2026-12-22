import Order67G11AnchorTenMiss

/-! A pure root of degree ten with at most nine outsiders missed
by the bare neighbourhood has contact at least 120. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z a b c u v : Fin 67}

open Erdos151.Order67.G11.PureAnchor.Small

theorem weight_lower (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    2 * (Z G x).card ≤ 2 * (misses G x).card + ∑ y ∈ S G x, cost G x y := by
  rw [← sum_weight,misses,card_filter,mul_sum,← sum_add_distrib]
  have bound (z) : 2 ≤ 2 * (if ¬(A G x z).Nonempty then 1 else 0) + weight G x z := by
    unfold weight
    by_cases a : (A G x z).Nonempty
    · rw [if_neg (not_not.mpr a)]
      have := card_pos.mpr a
      split <;> omega
    rw [if_pos a]
    omega
  simpa only [sum_const,smul_eq_mul,mul_comm 2 (Z G x).card] using
    sum_le_sum (s:=Z G x) (fun v _ => bound v)

theorem one_all (eq : (full G x).card + (∑ y ∈ S G x, m G x y) ≤ G.degree x)
    (hy : y ∈ S G x) : m G x y ≤ 1 := by
  rw [← card_S,full,card_filter,← sum_add_distrib,← add_sum_erase _ _ hy] at eq
  have rest := sum_le_sum (s := (S G x).erase y) (f:=fun _ => (1 : Nat))
    (g:=fun w => (if m G x w = 0 then 1 else 0) + m G x w)
    (fun _ _ => by split <;> omega)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hy] at rest
  omega

theorem defect_nine (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (small : (Z G x).card ≤ 9) :
    2 * (Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 12 := by
  by_contra! bad
  have covers := full_plus_defect G x
  by_cases f : 6 ≤ (full G x).card
  · have low := cost_sum (G:=G) (x:=x)
      (fun _ hz => A_nonempty spare pure cap (by omega) f hz)
    have high := sum_le_sum (s := S G x) (fun y hy => (cost_bounds h4 pure cap hy small).1)
    rw [← mul_sum] at high
    omega
  have limited := misses_three h4 cap spare pure d (by omega) (by omega)
  have high := sum_le_sum (s := S G x) (fun y hy =>
    (cost_bounds h4 pure cap hy small).2 (one_all (by omega) hy))
  rw [← mul_sum] at high
  have := weight_lower G x
  omega

theorem floor_of_defect (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (defect : 2 * (Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 12) :
    120 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have num : (outsiderSet G x).card = 56 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 40 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 40 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have := lambda_lower G x
  omega

theorem floor_nine (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (small : (Z G x).card ≤ 9) :
    120 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z :=
  floor_of_defect cap pure d (defect_nine h4 cap spare pure d small)

#print axioms defect_nine
#print axioms floor_nine
end Erdos151.Order67.G11.PureAnchor.Ten
