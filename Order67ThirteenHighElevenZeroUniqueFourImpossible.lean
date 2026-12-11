import Order67ThirteenHighElevenZeroUniqueFourExteriorTenGrades

/-! Exclusion of the unique grade-eleven hub with four low spokes at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  obtain ⟨⟨s,⟨hs,hs10⟩,hsOnly⟩,U,hSub,hIndU,hU3,w,hw,hw10,hw5,hCol⟩ :=
    rank_eleven_zero_unique_four_has_old_and_exterior_ten
      c hH hAlpha hZero hpH hp11 hp4 hUnique
  have hwW : w ∈ W := hSub hw
  have hwH := (mem_sdiff.mp hwW).1
  have hsH := (mem_filter.mp hs).1
  have hExterior := rank_eleven_zero_unique_four_old_ten_exterior_row
    c hH hAlpha hZero hpH hp11 hp4 hUnique hIndU hU3 hSub hw hw10 hw5 hCol hs hs10
  change W.filter (Bare G s) = W.erase w at hExterior
  obtain ⟨hWrow,hW2⟩ := rank_eleven_zero_unique_four_exterior_ten_neighbors
    hH hpH hp11 hp4 hIndU hU3 hSub hw hw10 hw5 hCol
  change W.filter (Bare G w) = W \ U at hWrow
  change (W \ U).card = 2 at hW2
  have hOldGrades := rank_eleven_zero_unique_four_exterior_ten_neighbor_grades
    c hH hAlpha hZero hpH hp11 hp4 hUnique hwW hCol hs hs10 hExterior
  obtain ⟨_,hLarge,_⟩ := rank_eleven_zero_unique_four_columns c hH hAlpha hZero hpH hp11 hp4 hUnique
  change (W.filter (fun x => 3 ≤ bareContacts G S x)).card ≤ 1 at hLarge
  change bareContacts G S w = 3 at hCol
  have hGrades : ∀ x ∈ H, x ≠ p → x ≠ w → x ≠ s → bareDegree G x ≤ 9 := by
    intro x hxH hxp hxw hxs
    have hCap := hUnique x hxH hxp
    by_contra! h
    have hx10 : bareDegree G x = 10 := by omega
    by_cases hxS : x ∈ S
    · exact hxs (hsOnly x ⟨hxS,hx10⟩)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun hm => (mem_insert.mp hm).elim hxp hxS⟩
    by_cases hxU : x ∈ U
    · have hxCol : bareContacts G S x = 3 := rank_eleven_zero_unique_four_triple_ten_column
        c hH hAlpha hZero hpH hp11 hp4 hUnique hIndU hU3 hSub hxU hx10
      have hxL : x ∈ W.filter (fun x => 3 ≤ bareContacts G S x) := mem_filter.mpr ⟨hxW,by omega⟩
      have hwL : w ∈ W.filter (fun x => 3 ≤ bareContacts G S x) := mem_filter.mpr ⟨hwW,by omega⟩
      exact hxw (Finset.card_le_one.mp hLarge x hxL w hwL)
    have hxRow : x ∈ W.filter (Bare G w) := hWrow.symm ▸ mem_sdiff.mpr ⟨hxW,hxU⟩
    exact (Nat.not_lt_of_ge (hOldGrades x (mem_filter.mpr ⟨hxH,(mem_filter.mp hxRow).2⟩))) h
  let A := bareRow G w
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card w).trans hw10
  have hA5 : (A ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) w).1
    change (A ∩ H).card + spokes G H w = bareDegree G w at h
    omega
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent w
  have hRawCap (B : Finset (Fin 67)) (k : ℕ)
      (hHigh : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 9 * (B ∩ H).card + k) :
      (∑ x ∈ B, bareDegree G x) ≤ 5 * B.card + 4 * (B ∩ H).card + k := by
    have hLo := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := card_sdiff_add_card_inter B H
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSplit
    omega
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hEff := effective_floor_at_local_ten c.fourFree c.no14 hAInd hLocal hA10
    change 63 ≤ effective G A at hEff
    have hwA : w ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hAw : bareContacts G A w = 10 := by
      have hSame : A.filter (Bare G w) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G w)).card = 10
      rw [hSame,hA10]
    have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ w, hwA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hAInd
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hHigh := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 9)
      (fun x hx => hOldGrades x (mem_filter.mpr ⟨(mem_inter.mp hx).2,
        (mem_filter.mp (mem_inter.mp hx).1).2⟩))
    rw [sum_const,smul_eq_mul] at hHigh
    have hCap := hRawCap A 0 (by omega)
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAInd hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLo : (A \ J).card ≤ 1 := hStep.lost
  have hPart := card_sdiff_add_card_inter A J
  have hRetain : A ∩ J ⊆ J.filter (Bare G w) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hCC := card_le_card hRetain
  change (A ∩ J).card ≤ bareContacts G J w at hCC
  have hJC : 9 ≤ bareContacts G J w := by omega
  have hwJ : w ∉ J := by
    intro h
    have hpos : 0 < (J.filter (Bare G w)).card := by change 0 < bareContacts G J w; omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    have hb := (mem_filter.mp hx).2
    exact hJ h (mem_filter.mp hx).1 hb.1.ne hb.1
  have hpJ : p ∉ J := by
    intro hp
    have hSubA : S.filter (Bare G w) ⊆ A := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hSubLost : S.filter (Bare G w) ⊆ A \ J := by
      intro x hx
      refine mem_sdiff.mpr ⟨hSubA hx,?_⟩
      intro hxJ
      have hpx := (mem_filter.mp (mem_filter.mp hx).1).2
      exact hJ hp hxJ hpx.1.ne hpx.1
    have hh := card_le_card hSubLost
    change bareContacts G S w ≤ _ at hh
    omega
  have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  change 74 ≤ effective G J at hEff
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have houtW : w ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hwJ⟩
  have hwEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) houtW
  let T := J ∩ H
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change T.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have hTgrade : (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card + 1 := by
    have hPoint : ∀ x ∈ T, bareDegree G x ≤ 9 + if x = s then 1 else 0 := by
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases he : x = s
      · simp [he,hs10]
      · simpa [he] using hGrades x hxH (fun h => hpJ (h ▸ hxJ))
          (fun h => hwJ (h ▸ hxJ)) he
    have h := sum_le_sum hPoint
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    simp only [sum_ite_eq'] at h
    split at h <;> omega
  have hJCap := hRawCap J 1 hTgrade
  have hT7 : T.card = 7 := by change _ ≤ 5 * J.card + 4 * T.card + 1 at hJCap; omega
  have hKeep : A ∩ H ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (W \ U).card by omega)
  have hvW := (mem_sdiff.mp hv).1
  have hvw : v ≠ w := fun he => (mem_sdiff.mp hv).2 (he.symm ▸ hw)
  have hvBare : Bare G w v := (mem_filter.mp (hWrow.symm ▸ hv)).2
  have hvA : v ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvBare⟩,(mem_sdiff.mp hvW).1⟩
  have hsv : Bare G s v := (mem_filter.mp (hExterior.symm ▸ mem_erase.mpr ⟨hvw,hvW⟩)).2
  have hsJ : s ∉ J := fun h => hJ h (hKeep hvA) hsv.1.ne hsv.1
  have hJGrade := sum_le_sum (s := T) (f := bareDegree G) (g := fun _ => 9) (fun x hx => by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    exact hGrades x hxH (fun h => hpJ (h ▸ hxJ)) (fun h => hwJ (h ▸ hxJ)) (fun h => hsJ (h ▸ hxJ)))
  rw [sum_const,smul_eq_mul] at hJGrade
  have hJCap' := hRawCap J 0 (by simpa only [T,Nat.add_zero,Nat.mul_comm] using hJGrade)
  change _ ≤ 5 * J.card + 4 * T.card + 0 at hJCap'
  have hCover : T ⊆ J.filter (Bare G p) ∪ J.filter (Bare G s) := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxJ,(mem_filter.mp hxS).2⟩)
    · have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
      have hxw : x ≠ w := fun he => hwJ (he ▸ hxJ)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      have hxs : x ∈ W.filter (Bare G s) := hExterior.symm ▸ mem_erase.mpr ⟨hxw,hxW⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hxJ,(mem_filter.mp hxs).2⟩)
  have hCross := (card_le_card hCover).trans (card_union_le _ _)
  change T.card ≤ bareContacts G J p + bareContacts G J s at hCross
  have hps : p ≠ s := (mem_filter.mp hs).2.1.ne
  have hpw : p ≠ w := fun he => (mem_sdiff.mp hwW).2 (he ▸ mem_insert_self p S)
  have hsw : s ≠ w := fun he => (mem_sdiff.mp hwW).2 (mem_insert_of_mem (he ▸ hs))
  have hTriple : ({p,s,w} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (insert_subset (mem_sdiff.mpr ⟨mem_univ _,hsJ⟩) (singleton_subset_iff.mpr houtW))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hTriple (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [hps,hpw]),sum_insert (by simpa using hsw),sum_singleton] at hEx
  omega

#print axioms rank_eleven_zero_unique_four_impossible
end Erdos151.Order67
