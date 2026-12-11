import Order67ThirteenHighElevenZeroSixSpokeBudget

/-! Tight five-high bare sums fix all five high types. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem five_high_types_of_tight_bare_sum
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {m : ℕ}
    (hUH : U ⊆ H) (hU5 : U.card = 5)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hScore : 40 + m ≤ ∑ x ∈ U, bareDegree G x)
    (hDeficit : (∑ x ∈ U, (6 - spokes G H x)) ≤ m) :
    let Y := U.filter (fun x => bareDegree G x = 9)
    let X := U.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
    Y.card = m ∧ X.card = 5 - m ∧ U = Y ∪ X ∧ (∀ x ∈ Y, spokes G H x = 5) := by
  intro Y X
  let Z := U.filter (fun x => bareDegree G x = 8)
  let R := Z.filter (fun x => spokes G H x ≠ 6)
  let d := ∑ x ∈ U, (6 - spokes G H x)
  change d ≤ m at hDeficit
  have hFilterY : U.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y]
  have hFilterZ : U.filter (fun x => x ∈ Z) = Z := by ext x; simp [Z]
  have hGradeProfile (x : Fin 67) (hx : x ∈ U) :
      bareDegree G x ≤ 7 + (if x ∈ Y then 2 else 0) + (if x ∈ Z then 1 else 0) := by
    have hb := hGrade x (hUH hx)
    by_cases h9 : bareDegree G x = 9
    · simp [Y,Z,hx,h9]
    by_cases h8 : bareDegree G x = 8
    · simp [Y,Z,hx,h8]
    simp [Y,Z,hx,h9,h8]
    omega
  have hPrecise := sum_le_sum hGradeProfile
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,←sum_filter,
    hFilterY,hFilterZ,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hPrecise
  have hDis : Disjoint Y Z := disjoint_left.mpr fun x hx hy => by
    have h9 := (mem_filter.mp hx).2
    have h8 := (mem_filter.mp hy).2
    omega
  have hYC := card_le_card (union_subset (filter_subset (fun x => bareDegree G x = 9) U)
    (filter_subset (fun x => bareDegree G x = 8) U))
  change (Y ∪ Z).card ≤ U.card at hYC
  rw [card_union_of_disjoint hDis] at hYC
  have hFilterR : U.filter (fun x => x ∈ R) = R := by ext x; simp [R,Z,and_assoc]
  have hD (x : Fin 67) (hx : x ∈ U) :
      (if x ∈ Y then (1 : ℕ) else 0) + (if x ∈ R then 1 else 0) ≤ 6 - spokes G H x := by
    by_cases hy : x ∈ Y
    · have hs := hNo x (hUH hx) (mem_filter.mp hy).2
      have hnR : x ∉ R := fun hh => disjoint_left.mp hDis hy (mem_filter.mp hh).1
      simp [hy,hnR]
      omega
    by_cases hR : x ∈ R
    · have hne := (mem_filter.mp hR).2
      have hs := hSp x (hUH hx)
      simp [hy,hR]
      omega
    simp [hy,hR]
  have hDS := sum_le_sum hD
  rw [sum_add_distrib,←sum_filter,←sum_filter,hFilterY,hFilterR,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hDS
  change Y.card + R.card ≤ d at hDS
  have hZX : Z.filter (fun x => ¬spokes G H x ≠ 6) = X := by ext x; simp [X,Z,and_assoc]
  have hXR := card_filter_add_card_filter_not (s := Z) (fun x => spokes G H x ≠ 6)
  change R.card + (Z.filter (fun x => ¬spokes G H x ≠ 6)).card = Z.card at hXR
  rw [hZX] at hXR
  have hYm : Y.card = m := by omega
  have hXm : X.card = 5 - m := by omega
  have hXY : Disjoint Y X := disjoint_left.mpr fun x hx hy => by
    have hb := (mem_filter.mp hx).2
    have hb' := (mem_filter.mp hy).2.1
    omega
  have hCover : Y ∪ X ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have hEq : Y ∪ X = U := by
    apply eq_of_subset_of_card_le hCover
    rw [card_union_of_disjoint hXY]
    omega
  refine ⟨hYm,hXm,hEq.symm,?_⟩
  intro y hy
  have hyU := (mem_filter.mp hy).1
  have hs := hNo y (hUH hyU) (mem_filter.mp hy).2
  have hRep := sum_erase_add U (fun x => 6 - spokes G H x) hyU
  have hOther := sum_le_sum (s := Y.erase y) (f := fun _ => 1) (g := fun x => 6 - spokes G H x) (by
    intro x hx
    have hxY : x ∈ Y := mem_of_mem_erase hx
    obtain ⟨hxU,hx9⟩ := mem_filter.mp hxY
    have h := hNo x (hUH hxU) hx9
    omega)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hy,hYm] at hOther
  have hSub := erase_subset_erase (filter_subset (fun x => bareDegree G x = 9) U) (a := y)
  change Y.erase y ⊆ U.erase y at hSub
  have hPos : 0 < m := hYm ▸ card_pos.mpr ⟨y,hy⟩
  have hLe := sum_le_sum_of_subset_of_nonneg hSub (f := fun x => 6 - spokes G H x)
    (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ U.erase y, (6 - spokes G H x)) + (6 - spokes G H y) = d at hRep
  omega

#print axioms five_high_types_of_tight_bare_sum
end Erdos151.Order67
