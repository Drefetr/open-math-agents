import Order67ThirteenHighElevenIsolatedBudget
import Order67ThirteenHighElevenRawDeficit

/-! Each selected ordinary-isolated eight-spoke high reduces the raw upper bound by one. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_isolated_high_grade_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬G.Adj x y) (hu : u ∈ isolates G H) :
    bareDegree G u = 8 := by
  have hZero : H.filter (Bare G u) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    hIso u hu y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
  obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  rw [hRow] at hCut
  have h0 : bareContacts G H u = 0 := by simp [bareContacts,hZero]
  have hu8 := (mem_filter.mp hu).2
  omega

open Classical in
theorem rank_eleven_isolated_raw_deficit_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬G.Adj x y) :
    (∑ v ∈ I, bareDegree G v) + (I ∩ isolates G H).card ≤
      5 * I.card + 4 * (I ∩ H).card + sevenDeficit G H I := by
  let U := isolates G H
  let S := I ∩ H
  have hEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + (if v ∈ U then 1 else 0) ≤ 9 + (7 - spokes G H v) := by
    by_cases hvU : v ∈ U
    · rw [if_pos hvU,rank_eleven_isolated_high_grade_eight hIso hvU]
      omega
    · rw [if_neg hvU,add_zero]
      exact rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp hv).2
  have hSel : S.filter (fun v => v ∈ U) = I ∩ U := by
    ext v
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hHi := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHi
  have hLo := sum_le_sum (s := I \ H) (g := fun _ => 5) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : I ∩ H ⊆ I)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (∑ v ∈ I ∩ H, bareDegree G v) + (I ∩ U).card ≤
    (I ∩ H).card * 9 + sevenDeficit G H I at hHi
  change _ + (I ∩ U).card ≤ _
  omega

#print axioms rank_eleven_isolated_high_grade_eight
#print axioms rank_eleven_isolated_raw_deficit_cap
open Classical in
theorem rank_eleven_isolated_raw_ten_discount
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H)
    (hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬G.Adj x y)
    (hTen : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) :
    let S := J ∩ H
    let V := J ∩ isolates G H
    let P := S.filter (fun x => bareDegree G x = 10)
    (∑ x ∈ J, bareDegree G x) + V.card ≤ 5 * J.card + 4 * S.card + P.card ∧
      2 * P.card ≤ sevenDeficit G H J ∧ P.card + V.card ≤ S.card := by
  intro S V P
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl isolates_subset
  have hPsub : P ⊆ S := filter_subset _ _
  have hPdis : Disjoint P V := disjoint_left.mpr (by
    intro x hx hxV
    have h8 := rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hxV).2
    have h10 := (mem_filter.mp hx).2
    omega)
  have hPV := card_le_card (union_subset hPsub hVS)
  rw [card_union_of_disjoint hPdis] at hPV
  have hB (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ V then 1 else 0) ≤ 9 + (if x ∈ P then 1 else 0) := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have h10cap := hTen x hxH
    by_cases hv : x ∈ V
    · have h8 := rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hv).2
      rw [if_pos hv]
      omega
    · rw [if_neg hv]
      by_cases h10 : bareDegree G x = 10
      · rw [if_pos (mem_filter.mpr ⟨hx,h10⟩ : x ∈ P),h10]
      · rw [if_neg (fun h : x ∈ P => h10 (mem_filter.mp h).2)]
        omega
  have hD (x : Fin 67) (hx : x ∈ P) : 2 ≤ 7 - spokes G H x := by
    obtain ⟨hxS,hx10⟩ := mem_filter.mp hx
    have hh := hSp x (mem_inter.mp hxS).2 hx10
    omega
  have hDef := sum_le_sum hD
  rw [sum_const,smul_eq_mul] at hDef
  have hDefLe := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x) hPsub
    (fun _ _ _ => Nat.zero_le _)
  have hUpper := sum_le_sum hB
  have hF {A : Finset (Fin 67)} (h : A ⊆ S) : S.filter (fun x => x ∈ A) = A :=
    ext fun x => by
      simp only [mem_filter]
      exact ⟨And.right,fun hx => ⟨h hx,hx⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_const,smul_eq_mul,←sum_filter,←sum_filter,
    hF hVS,hF hPsub,sum_const,smul_eq_mul,sum_const,smul_eq_mul,mul_one,mul_one] at hUpper
  have hL := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hCards := card_sdiff_add_card_inter J H
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  change (J \ H).card + S.card = J.card at hCards
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
  change (∑ x ∈ P, (7 - spokes G H x)) ≤ sevenDeficit G H J at hDefLe
  exact ⟨by omega,by omega,hPV⟩

#print axioms rank_eleven_isolated_raw_ten_discount
end Erdos151.Order67
