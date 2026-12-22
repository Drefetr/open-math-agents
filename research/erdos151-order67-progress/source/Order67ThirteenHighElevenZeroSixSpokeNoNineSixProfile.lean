import Order67ThirteenHighElevenZeroSixSpokeBudget

/-! Maximum eleven-sets give five type-(8,6) highs when type (9,6) is absent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_maximum_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    let S := I ∩ H
    let Y := S.filter (fun x => bareDegree G x = 9)
    let X := S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
    5 ≤ X.card ∧ ((S.card = 6 ∧ Y.card = 1 ∧ X.card = 5) ∨
      (S.card = 7 ∧ Y.card = 0 ∧ ∀ x ∈ S, spokes G H x = 6)) := by
  intro S Y X
  let B := S.filter (fun x => bareDegree G x = 8)
  let Z := B.filter (fun x => spokes G H x ≠ 6)
  let d := ∑ x ∈ S, (6 - spokes G H x)
  have hCap := (rank_eleven_six_spoke_local_eleven_budget (u := (0 : Fin 67)) c hH hAlpha hSp hI hI11).1
  change S.card + d ≤ 7 at hCap
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hRawCap := c.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hHi := sum_le_sum (s := S) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi
  have hFilterY : S.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y, and_assoc]
  have hFilterB : S.filter (fun x => x ∈ B) = B := by ext x; simp [B, and_assoc]
  have hFilterZ : S.filter (fun x => x ∈ Z) = Z := by ext x; simp [Z,B,and_assoc]
  have hProfile (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 7 + (if x ∈ Y then 2 else 0) + (if x ∈ B then 1 else 0) := by
    have hb := hGrade x (mem_inter.mp hx).2
    by_cases h9 : bareDegree G x = 9
    · simp [Y,B,hx,h9]
    by_cases h8 : bareDegree G x = 8
    · simp [Y,B,hx,h8]
    simp [Y,B,hx,h9,h8]
    omega
  have hPrecise := sum_le_sum hProfile
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,←sum_filter,
    hFilterY,hFilterB,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hPrecise
  have hDis : Disjoint Y B := disjoint_left.mpr fun x hx hy => by
    have h9 := (mem_filter.mp hx).2
    have h8 := (mem_filter.mp hy).2
    omega
  have hYC := card_le_card (union_subset (filter_subset (fun x => bareDegree G x = 9) S)
    (filter_subset (fun x => bareDegree G x = 8) S))
  change (Y ∪ B).card ≤ S.card at hYC
  rw [card_union_of_disjoint hDis] at hYC
  have hD (x : Fin 67) (hx : x ∈ S) :
      (if x ∈ Y then (1 : ℕ) else 0) + (if x ∈ Z then 1 else 0) ≤ 6 - spokes G H x := by
    by_cases hy : x ∈ Y
    · have hb := (mem_filter.mp hy).2
      have hSp := hNo x (mem_inter.mp hx).2 hb
      have hnz : x ∉ Z := fun hz => disjoint_left.mp hDis hy (mem_filter.mp hz).1
      simp [hy,hnz]
      omega
    by_cases hz : x ∈ Z
    · have hne := (mem_filter.mp hz).2
      have hSp := hSp x (mem_inter.mp hx).2
      simp [hy,hz]
      omega
    simp [hy,hz]
  have hDS := sum_le_sum hD
  rw [sum_add_distrib,←sum_filter,←sum_filter,hFilterY,hFilterZ,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hDS
  change Y.card + Z.card ≤ d at hDS
  have hBX : B.filter (fun x => ¬spokes G H x ≠ 6) = X := by ext x; simp [X,B,and_assoc]
  have hXZ := card_filter_add_card_filter_not (s := B) (fun x => spokes G H x ≠ 6)
  change Z.card + (B.filter (fun x => ¬spokes G H x ≠ 6)).card = B.card at hXZ
  rw [hBX] at hXZ
  have hS : S.card = 6 ∨ S.card = 7 := by omega
  constructor
  · omega
  rcases hS with h6 | h7
  · exact Or.inl ⟨h6,by omega,by omega⟩
  · refine Or.inr ⟨h7,by omega,?_⟩
    intro x hx
    have hD := single_le_sum (s := S) (f := fun x => 6 - spokes G H x) (fun _ _ => Nat.zero_le _) hx
    change 6 - spokes G H x ≤ d at hD
    have hSp := hSp x (mem_inter.mp hx).2
    omega

#print axioms rank_eleven_six_spoke_no_nine_six_maximum_profile
end Erdos151.Order67
