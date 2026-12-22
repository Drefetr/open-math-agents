import Order67ThirteenHighElevenZeroUniqueThreeNoAExteriorNoD

/-! The no-A, no-ten old row also forces exterior grades at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

private theorem reverseBareExtTen {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

open Classical in
theorem rank_eleven_zero_unique_three_no_A_no_old_ten_exterior_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hNoTen : ∀ x ∈ H.filter (Bare G p), bareDegree G x ≠ 10) :
    ∀ w ∈ H \ insert p (H.filter (Bare G p)), bareDegree G w ≤ 9 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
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
  have hCols := rank_eleven_zero_unique_three_no_old_A_columns
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  have hNeighbor (v : Fin 67) (hv : v ∈ W) :
      H.filter (Bare G v) = S.filter (Bare G v) ∪ W.filter (Bare G v) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH,hvx⟩ := mem_filter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hvx⟩)
      · have hxp : x ≠ p := fun he => (mem_sdiff.mp hv).2
          (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,reverseBareExtTen (he ▸ hvx)⟩))
        have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun hm => (mem_insert.mp hm).elim hxp hxS⟩
        exact mem_union_right _ (mem_filter.mpr ⟨hxW,hvx⟩)
    · intro hx
      rcases mem_union.mp hx with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hSplitCount (v : Fin 67) (hv : v ∈ W) :
      2 + (W.filter (Bare G v)).card + spokes G H v = bareDegree G v := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) v
    rw [hr] at h
    change (H.filter (Bare G v)).card + spokes G H v = _ at h
    have hDisj : Disjoint (S.filter (Bare G v)) (W.filter (Bare G v)) :=
      Finset.disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_insert_of_mem (mem_filter.mp hx).1)
    rw [hNeighbor v hv,card_union_of_disjoint hDisj] at h
    have hCol : (S.filter (Bare G v)).card = 2 := hCols v hv
    omega
  intro w hw
  have hwH := (mem_sdiff.mp hw).1
  have hwp : w ≠ p := fun he => (mem_sdiff.mp hw).2 (he ▸ mem_insert_self _ _)
  have hwCap := hUnique w hwH hwp
  by_contra! hBad
  have hw10 : bareDegree G w = 10 := by omega
  have hwNot6 := rank_eleven_zero_unique_three_no_old_A_no_exterior_D
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hw hw10
  have hwPoint := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hwH
  have hRowSub : W.filter (Bare G w) ⊆ W.erase w := fun v hv =>
    mem_erase.mpr ⟨(mem_filter.mp hv).2.1.ne.symm,(mem_filter.mp hv).1⟩
  have hW3 : (W.erase w).card = 3 := by rw [card_erase_of_mem hw,hW4]
  have hRW := card_le_card hRowSub
  have hSplit := hSplitCount w hw
  have hw5 : spokes G H w = 5 := by omega
  have hRow : W.filter (Bare G w) = W.erase w := eq_of_subset_of_card_le hRowSub (by omega)
  have hWInd : G.IsIndepSet (W.erase w) := by
    rw [←hRow]
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) w
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hOther (v : Fin 67) (hv : v ∈ H) (hvp : v ≠ p) (hvw : v ≠ w) :
      bareDegree G v ≤ 9 := by
    have hCap := hUnique v hv hvp
    by_contra! hn
    have hv10 : bareDegree G v = 10 := by omega
    by_cases hvS : v ∈ S
    · exact hNoTen v hvS hv10
    have hvW : v ∈ W := mem_sdiff.mpr ⟨hv,fun hm => (mem_insert.mp hm).elim hvp hvS⟩
    have hs := hSplitCount v hvW
    have hBound : W.filter (Bare G v) ⊆ {w} := by
      intro y hy
      by_contra hyn
      have hvy := (mem_filter.mp hy).2
      have hyw : y ≠ w := fun he => hyn (mem_singleton.mpr he)
      exact hWInd (mem_erase.mpr ⟨hvw,hvW⟩) (mem_erase.mpr ⟨hyw,(mem_filter.mp hy).1⟩)
        hvy.1.ne hvy.1
    have h := card_le_card hBound
    rw [card_singleton] at h
    have hpnt := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hv
    omega
  let A := bareRow G w
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card w).trans hw10
  have hA5 : (A ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) w).1
    change (A ∩ H).card + spokes G H w = _ at h
    omega
  have hAlo : (A \ H).card = 5 := by have h := card_sdiff_add_card_inter A H; omega
  have hInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent w
  have hpA : p ∉ A := fun h => (mem_sdiff.mp hw).2
    (mem_insert_of_mem (mem_filter.mpr ⟨hwH,reverseBareExtTen (mem_filter.mp h).2⟩))
  have hwA : w ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCap (B : Finset (Fin 67)) (k : ℕ) (hb : (∑ v ∈ B ∩ H, bareDegree G v) + k ≤ 9 * (B ∩ H).card) :
      (∑ v ∈ B, bareDegree G v) + k ≤ 5 * B.card + 4 * (B ∩ H).card := by
    have hLo := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSum
    have hPart := card_sdiff_add_card_inter B H
    omega
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hEff := effective_floor_at_local_ten c.fourFree c.no14 hInd hLocal hA10
    change 63 ≤ effective G A at hEff
    have hCon : bareContacts G A w = 10 := by
      have hf : A.filter (Bare G w) = A := filter_eq_self.mpr fun v hv => (mem_filter.mp hv).2
      change (A.filter (Bare G w)).card = 10
      rw [hf,hA10]
    have hEx := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ w,hwA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    change (∑ v ∈ A, bareDegree G v) = effective G A +
      ∑ v ∈ univ \ A, (bareContacts G A v - 2) at hRaw
    have hHi := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 9)
      (fun v hv => hOther v (mem_inter.mp hv).2 (fun he => hpA (he ▸ (mem_inter.mp hv).1))
        (fun he => hwA (he ▸ (mem_inter.mp hv).1)))
    rw [sum_const,smul_eq_mul] at hHi
    have hb := hCap A 0 (by omega)
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hInd hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hPart := card_sdiff_add_card_inter A J
  have hRet : A ∩ J ⊆ J.filter (Bare G w) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hC := card_le_card hRet
  change _ ≤ bareContacts G J w at hC
  have hW9 : 9 ≤ bareContacts G J w := by omega
  have hwJ : w ∉ J := by
    intro h
    have hPos : 0 < (J.filter (Bare G w)).card := by change 0 < bareContacts G J w; omega
    obtain ⟨v,hv⟩ := card_pos.mp hPos
    have hb := (mem_filter.mp hv).2
    exact hJ h (mem_filter.mp hv).1 hb.1.ne hb.1
  have hpJ : p ∉ J := by
    intro h
    have hSub : S.filter (Bare G w) ⊆ A \ J := by
      intro v hv
      obtain ⟨hvS,hwv⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hwv⟩,?_⟩
      intro hvJ
      have hpv := (mem_filter.mp hvS).2
      exact hJ h hvJ hpv.1.ne hpv.1
    have hC := card_le_card hSub
    have hCol : (S.filter (Bare G w)).card = 2 := hCols w hw
    omega
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  change 74 ≤ effective G J at hEff
  have hLSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G w) := by
    intro v hv
    obtain ⟨hvA,hvH⟩ := mem_sdiff.mp (mem_inter.mp hv).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvH⟩,(mem_filter.mp hvA).2⟩
  have hLCon := card_le_card hLSub
  change _ ≤ bareContacts G (J \ H) w at hLCon
  have hLLost := card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))
  have hLP := card_sdiff_add_card_inter (A \ H) J
  have hLow : 4 ≤ bareContacts G (J \ H) w := by omega
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ v ∈ isolates G H, ∀ x ∈ H, ¬ G.Adj v x := by rw [hEmpty]; simp
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hwH,hwJ⟩)
  simp [hEmpty,hJ11] at hMark
  change effective G J + bareContacts G (J \ H) w + sevenDeficit G H J ≤ 81 at hMark
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ v ∈ univ \ J, (bareContacts G J v - 2) at hRaw
  have hwOut : w ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hwJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) hwOut
  let T := J ∩ H
  have hGrade : ∀ v ∈ T, bareDegree G v ≤ 9 := fun v hv =>
    hOther v (mem_inter.mp hv).2 (fun h => hpJ (h ▸ (mem_inter.mp hv).1))
      (fun h => hwJ (h ▸ (mem_inter.mp hv).1))
  have hHi := sum_le_sum (s := T) (f := bareDegree G) (g := fun _ => 9) hGrade
  rw [sum_const,smul_eq_mul] at hHi
  have hJCap := hCap J 0 (by change (∑ v ∈ T, bareDegree G v) + 0 ≤ 9 * T.card; omega)
  change _ ≤ 5 * J.card + 4 * T.card at hJCap
  have hWidth := enlargement_chain_high_count (H := H)
    (show EnlargementChain A J 1 from .step hStep.size hStep.lost (.refl J))
  change T.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have hT7 : T.card = 7 := by omega
  have hKeep : A ∩ H ⊆ J := by apply sdiff_eq_empty_iff_subset.mp; apply card_eq_zero.mp; omega
  have hTOutside : T \ S ⊆ W.erase w := by
    intro v hv
    obtain ⟨hvT,hvS⟩ := mem_sdiff.mp hv
    obtain ⟨hvJ,hvH⟩ := mem_inter.mp hvT
    have hvp : v ≠ p := fun h => hpJ (h ▸ hvJ)
    have hvw : v ≠ w := fun h => hwJ (h ▸ hvJ)
    exact mem_erase.mpr ⟨hvw,mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hvS⟩⟩
  have hS4 : 4 ≤ (T ∩ S).card := by
    have h := card_le_card hTOutside
    have hp := card_sdiff_add_card_inter T S
    omega
  have hSubP : T ∩ S ⊆ J.filter (Bare G p) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1,(mem_filter.mp (mem_inter.mp hv).2).2⟩
  have hPCon := card_le_card hSubP
  change _ ≤ bareContacts G J p at hPCon
  have hpw : p ≠ w := hwp.symm
  have hPair : ({p,w} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩) (singleton_subset_iff.mpr hwOut)
  have hExtra := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G J v - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpw),sum_singleton] at hExtra
  have hLower : 83 ≤ ∑ v ∈ J, bareDegree G v := by omega
  have hExact : ∀ v ∈ T, bareDegree G v = 9 := by
    intro v hv
    by_contra hn'
    have hStrict := sum_lt_sum hGrade ⟨v,hv,by have := hGrade v hv; omega⟩
    rw [sum_const,smul_eq_mul] at hStrict
    have h := hCap J 1 (by change (∑ v ∈ T, bareDegree G v) + 1 ≤ 9 * T.card; omega)
    change _ ≤ 5 * J.card + 4 * T.card at h
    omega
  obtain ⟨_,_,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  have hDef := sum_le_sum (s := T ∩ S) (f := fun _ => 1)
    (g := fun v => 7 - spokes G H v) (fun v hv => by
      obtain ⟨hvT,hvS⟩ := mem_inter.mp hv
      have hb := hExact v hvT
      rcases hTypes v hvS with h | h | h <;> omega)
  rw [sum_const,smul_eq_mul,mul_one] at hDef
  have hDefAll := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
    (inter_subset_left : T ∩ S ⊆ T) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ sevenDeficit G H J at hDefAll
  omega

#print axioms rank_eleven_zero_unique_three_no_A_no_old_ten_exterior_grade_le_nine
end Erdos151.Order67
