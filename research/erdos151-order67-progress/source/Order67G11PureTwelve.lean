import Order67G11PureTwelvePairs
import Order67G11PureAnchorProtect

/-! A pure degree-twelve vertex in a completed graph has total doubled
contact at least 164. The three-outsider case needs no completion. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem full_plus_defect (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    G.degree x ≤ (full G x).card + ∑ y ∈ S G x, m G x y := by
  rw [← card_S,full,card_filter,← sum_add_distrib]
  simpa only [sum_const,smul_eq_mul,mul_one] using
    sum_le_sum (s := S G x) (f := fun _ => (1 : Nat))
      (g := fun y => (if m G x y = 0 then 1 else 0) + m G x y)
      (fun _ _ => by split <;> omega)

private theorem twelve_support (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 12)
    (small : (∑ y ∈ S G x, m G x y) ≤ 6) (z) (hz : z ∈ Z G x) :
    ∃ y ∈ S G x, z ∈ J G x y := by
  have := full_plus_defect G x
  have many : 6 ≤ (full G x).card := by omega
  obtain ⟨y,hy⟩ := A_nonempty spare pure cap (by omega) many hz
  obtain ⟨sy,adj⟩ := mem_filter.mp hy
  exact ⟨y,sy,mem_filter.mpr ⟨hz,adj⟩⟩

theorem twelve_positive (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 12)
    (hz : (Z G x).Nonempty) : 1 ≤ ∑ y ∈ S G x, m G x y := by
  by_contra! small
  obtain ⟨z,mem⟩ := hz
  obtain ⟨y,hy,j⟩ := twelve_support cap spare pure d (by omega) z mem
  exact small.not_ge ((defect_of_member h4 pure cap hy j).trans
    (single_le_sum (fun _ _ => Nat.zero_le _) hy))

theorem twelve_defect (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 2 := by
  have count := card_Z_twelve h4 pure cap d
  by_cases three : (Z G x).card = 3
  · have := twelve_three h4 pure cap d three
    omega
  by_contra! small
  have two : (Z G x).card = 2 := by omega
  have member := twelve_support cap spare pure d (by omega)
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have both := two_supported h4 pure cap ne (member a (by simp [eq])) (member b (by simp [eq]))
  omega

theorem twelve_floor (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 12) :
    164 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have num : (outsiderSet G x).card = 54 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 24 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 24 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have := twelve_defect h4 cap spare pure d
  have := lambda_lower G x
  omega

#print axioms twelve_positive
#print axioms twelve_defect
#print axioms twelve_floor
end Erdos151.Order67.G11.PureAnchor
