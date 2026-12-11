import Order67ThirteenHighElevenZeroUniqueThreeNoAExteriorGrades
import Order67ThirteenHighElevenZeroUniqueFourHasTriple

/-! No exterior nine-seven high remains after all grade-ten highs are excluded. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_A_anywhere
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hNoTen : ∀ x ∈ H.filter (Bare G p), bareDegree G x ≠ 10) :
    ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hExt := rank_eleven_zero_unique_three_no_A_no_old_ten_exterior_grade_le_nine
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hNoTen
  have hGrade (v : Fin 67) (hv : v ∈ H) (hvp : v ≠ p) : bareDegree G v ≤ 9 := by
    by_cases hvS : v ∈ S
    · have := hUnique v hv hvp
      have := hNoTen v hvS
      omega
    · exact hExt v (mem_sdiff.mpr ⟨hv,fun h => (mem_insert.mp h).elim hvp hvS⟩)
  have hW4 : W.card = 4 := by
    have hS8 : S.card = 8 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS8,hH]
  intro x hxH hx9 hx7
  have hxp : x ≠ p := fun he => by rw [he,hp11] at hx9; omega
  have hxS : x ∉ S := fun h => hNoA x h hx9 hx7
  have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
  let A := bareRow G x
  let R := A ∩ H
  have hR2 : R.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) x).1
    change R.card + spokes G H x = _ at h
    omega
  have hRrow : R = S.filter (Bare G x) := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvS,hxv⟩ := mem_filter.mp hv
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxv⟩,(mem_filter.mp hvS).1⟩
    · have hCol : (S.filter (Bare G x)).card = 2 :=
        rank_eleven_zero_unique_three_no_old_A_columns c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA x hxW
      omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
  have haS : a ∈ S := (mem_filter.mp (hRrow ▸ ha)).1
  have hpa := (mem_filter.mp haS).2
  have hxa := (mem_filter.mp (mem_inter.mp ha).1).2
  have hRawCap (B : Finset (Fin 67)) (k r : ℕ)
      (h : (∑ v ∈ B ∩ H, bareDegree G v) + k ≤ 9 * (B ∩ H).card + r) :
      (∑ v ∈ B, bareDegree G v) + k ≤ 5 * B.card + 4 * (B ∩ H).card + r := by
    have hLo := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSum
    have hPart := card_sdiff_add_card_inter B H
    omega
  have hNoTwo {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hChain : EnlargementChain A K 2) : False := by
    obtain ⟨hK11,hK6,hKeep,hDef,hRaw⟩ :=
      rank_eleven_zero_nine_seven_two_step_profile c hH hAlpha hZero hxH hx9 hx7 hK hChain
    have hpK : p ∉ K := fun h => hK h (hKeep ha) hpa.1.ne hpa.1
    have hxK : x ∉ K := fun h => hK h (hKeep ha) hxa.1.ne hxa.1
    let T := K ∩ H
    change T.card = 6 at hK6
    have hPt : ∀ v ∈ T, bareDegree G v ≤ 9 := fun v hv =>
      hGrade v (mem_inter.mp hv).2 (fun he => hpK (he ▸ (mem_inter.mp hv).1))
    have hExact : ∀ v ∈ T, bareDegree G v = 9 := by
      intro v hv
      by_contra hn
      have h := sum_lt_sum hPt ⟨v,hv,by have := hPt v hv; omega⟩
      rw [sum_const,smul_eq_mul] at h
      have hh := hRawCap K 1 0 (by change (∑ v ∈ T, bareDegree G v) + 1 ≤ 9 * T.card + 0; omega)
      change _ ≤ 5 * K.card + 4 * T.card at hh
      omega
    obtain ⟨_,_,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
      c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
    have hCost := sum_le_sum (s := T ∩ S) (f := fun _ => 1)
      (g := fun v => 7 - spokes G H v) (fun v hv => by
        obtain ⟨hvT,hvS⟩ := mem_inter.mp hv
        have hb := hExact v hvT
        rcases hTypes v hvS with h | h | h <;> omega)
    rw [sum_const,smul_eq_mul,mul_one] at hCost
    have hDefS := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
      (inter_subset_left : T ∩ S ⊆ T) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ sevenDeficit G H K at hDefS
    have hOutside : T \ S ⊆ W.erase x := by
      intro v hv
      obtain ⟨hvT,hvS⟩ := mem_sdiff.mp hv
      obtain ⟨hvK,hvH⟩ := mem_inter.mp hvT
      have hvp : v ≠ p := fun he => hpK (he ▸ hvK)
      have hvx : v ≠ x := fun he => hxK (he ▸ hvK)
      exact mem_erase.mpr ⟨hvx,mem_sdiff.mpr ⟨hvH,fun h => (mem_insert.mp h).elim hvp hvS⟩⟩
    have hOutside3 := card_le_card hOutside
    rw [card_erase_of_mem hxW,hW4] at hOutside3
    have hPart := card_sdiff_add_card_inter T S
    omega
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 hx9 hx7 hUnique
  have hLocal : OrdinaryLocal G J := by
    by_contra hn
    obtain ⟨K,hK,hNext⟩ := exists_ordinary_enlargement_step hJ hn
    exact hNoTwo hK (.step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl K)))
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card x).trans hx9
  have hJ10 : J.card = 10 := hStep.size.trans (by rw [hA9])
  have hEff := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  change 63 ≤ effective G J at hEff
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hPart := card_sdiff_add_card_inter A J
  have hRet : A ∩ J ⊆ J.filter (Bare G x) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hC := card_le_card hRet
  change _ ≤ bareContacts G J x at hC
  have hX8 : 8 ≤ bareContacts G J x := by omega
  have hxJ : x ∉ J := by
    intro h
    have hPos : 0 < (J.filter (Bare G x)).card := by change 0 < bareContacts G J x; omega
    obtain ⟨v,hv⟩ := card_pos.mp hPos
    have hb := (mem_filter.mp hv).2
    exact hJ h (mem_filter.mp hv).1 hb.1.ne hb.1
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,hxJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ v ∈ univ \ J, (bareContacts G J v - 2) at hRaw
  let T := J ∩ H
  have hHi : (∑ v ∈ T, bareDegree G v) ≤ 9 * T.card + 2 := by
    have hPt : ∀ v ∈ T, bareDegree G v ≤ 9 + if v = p then 2 else 0 := by
      intro v hv
      by_cases he : v = p
      · simp [he,hp11]
      · simpa [he] using hGrade v (mem_inter.mp hv).2 he
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    simp only [sum_ite_eq'] at h
    split at h <;> omega
  have hCap := hRawCap J 0 2 (by change (∑ v ∈ T, bareDegree G v) + 0 ≤ 9 * T.card + 2; omega)
  change _ ≤ 5 * J.card + 4 * T.card + 2 at hCap
  have hWidth := enlargement_chain_high_count (H := H)
    (show EnlargementChain A J 1 from .step hStep.size hStep.lost (.refl J))
  change T.card + (R \ J).card ≤ R.card + 2 * 1 at hWidth
  have hT4 : T.card = 4 := by omega
  have hKeep : R ⊆ J := by apply sdiff_eq_empty_iff_subset.mp; apply card_eq_zero.mp; omega
  have hpJ : p ∉ J := fun h => hJ h (hKeep ha) hpa.1.ne hpa.1
  have hBound := sum_le_sum (s := T) (f := bareDegree G) (g := fun _ => 9)
    (fun v hv => hGrade v (mem_inter.mp hv).2 (fun he => hpJ (he ▸ (mem_inter.mp hv).1)))
  rw [sum_const,smul_eq_mul] at hBound
  have hCap := hRawCap J 0 0 (by change (∑ v ∈ T, bareDegree G v) + 0 ≤ 9 * T.card + 0; omega)
  change _ ≤ 5 * J.card + 4 * T.card at hCap
  omega

#print axioms rank_eleven_zero_unique_three_no_A_anywhere
end Erdos151.Order67
