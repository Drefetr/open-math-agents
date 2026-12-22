import Order67ThirteenHighElevenZeroGradeEightPure

/-! A maximum eleven-set forces five pure grade-eight high vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_grade_eight_six_spokes_five
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    5 ≤ ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)).card := by
  let S := I ∩ H
  let P := S.filter (fun x => bareDegree G x = 8)
  let C := H \ I
  let L := I \ H
  let δ := ∑ x ∈ S, (6 - spokes G H x)
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have hCards := card_sdiff_add_card_inter I H
  change L.card + S.card = I.card at hCards
  have hHcards := card_sdiff_add_card_inter H I
  rw [inter_comm H I] at hHcards
  change C.card + S.card = H.card at hHcards
  have hLo := sum_le_sum (s := L) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hCs := sum_le_sum (s := C) (g := fun _ => 2) (fun x _ => min_le_right (bareContacts G S x) 2)
  rw [sum_const,smul_eq_mul] at hCs
  have hδ : (∑ x ∈ S, spokes G H x) + δ = S.card * 6 := by
    unfold δ
    rw [←sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (6 : ℕ) := sum_congr rfl fun x hx => by
        have := hSp x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hUpper := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, spokes G H x) +
    (∑ x ∈ C, min (bareContacts G S x) 2) at hUpper
  have hHi (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 7 + (if x ∈ P then 1 else 0) := by
    have hMax := hGrade x (mem_inter.mp hx).2
    by_cases he : bareDegree G x = 8
    · have hm : x ∈ P := mem_filter.mpr ⟨hx,he⟩
      simp [he,hm]
    · have hm : x ∉ P := fun h => he (mem_filter.mp h).2
      rw [if_neg hm]
      omega
  have hFilter : S.filter (fun x => x ∈ P) = P := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  have hUpperHi := sum_le_sum hHi
  rw [sum_add_distrib,←sum_filter,hFilter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hUpperHi
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hPsub : P ⊆ S := filter_subset _ _
  have hP := card_le_card hPsub
  have hT7 : S.card = 7 := by omega
  have hD0 : δ = 0 := by omega
  have hP5 : 5 ≤ P.card := by omega
  have hEach (x : Fin 67) (hx : x ∈ S) : spokes G H x = 6 := by
    have hD := single_le_sum (s := S) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    change 6 - spokes G H x ≤ δ at hD
    have h := hSp x (mem_inter.mp hx).2
    omega
  refine hP5.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hxS,hx8⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxS,hx8,hEach x hxS⟩

#print axioms rank_eleven_grade_eight_six_spokes_five
end Erdos151.Order67
