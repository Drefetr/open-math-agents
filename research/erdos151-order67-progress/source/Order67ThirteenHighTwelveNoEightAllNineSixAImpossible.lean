import Order67ThirteenHighTwelveNoEightAllNineSixADRetained

/-! The twelve named highs in a six-A configuration would need sixty distinct lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_all_nine_six_a_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA6 : (H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)).card = 6) : False := by
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  let D := sixAHighNeighbors G H
  change A.card = 6 at hA6
  obtain ⟨w, hwH, _, hPart, hD6, hw3, hD, hA2, hReg⟩ :=
    rank_twelve_no_eight_all_nine_six_a_highs ctx hH hAlpha hSp hB hA6
  change H.erase w = A ∪ D at hPart
  change D.card = 6 at hD6
  have hAH : A ⊆ H := filter_subset _ _
  have hDH : D ⊆ H := fun v hv => mem_of_mem_erase (hPart.symm ▸ mem_union_right _ hv)
  have hAD : Disjoint A D := disjoint_left.mpr fun v ha hd => by
    have h7 := (mem_filter.mp ha).2.2
    have h6 := (hD v hd).1
    omega
  have hAind := rank_twelve_no_eight_six_a_independent ctx hH hAlpha hSp hA6
  have hARows (v : Fin 67) (hv : v ∈ A) : ∃ R : Finset (Fin 67), R ⊆ (lows H).filter (Bare G v) ∧
      5 ≤ R.card ∧ ∀ l ∈ R, ∀ q ∈ H, Bare G q l → q = v := by
    obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp hv
    obtain ⟨J, hJ, hLocal, hJ11, hJ6, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp hvH hv9 hv7
    let C := bareRow G v ∩ H
    let S := (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    have hC2 : C.card = 2 := by
      have h := (bare_row_cut (G := G) (H := H) v).1
      change C.card + spokes G H v = bareDegree G v at h
      omega
    have hDis : Disjoint C S := disjoint_left.mpr fun x hxC hxS => by
      have hvx := (mem_filter.mp (mem_inter.mp hxC).1).2
      have hxA : x ∈ A := mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hxS).1).2, (mem_filter.mp hxS).2⟩
      exact hAind hv hxA hvx.1.ne hvx.1
    have hIncl : C ∪ S ⊆ J ∩ H := union_subset
      (fun x hx => mem_inter.mpr ⟨hKeep hx, (mem_inter.mp hx).2⟩) (filter_subset _ _)
    have hc := card_le_card hIncl
    rw [card_union_of_disjoint hDis, hC2, hJ6] at hc
    have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a ctx hH hAlpha hSp hvH hJ hJ11 hJ6 hRet hTotal
    change 4 ≤ S.card at hFour
    have hS4 : S.card = 4 := by omega
    refine ⟨(J \ H).filter (Bare G v), ?_, hRet, ?_⟩
    · intro l hl
      obtain ⟨hlJ, hvl⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hlJ).2⟩, hvl⟩
    · intro l hl q hq hql
      by_contra hqv
      obtain ⟨hlJ, hvl⟩ := mem_filter.mp hl
      exact rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive ctx hH hAlpha hSp hvH
        hJ hLocal hJ11 hJ6 hRet hTotal hS4 (mem_sdiff.mp hlJ).1 (mem_sdiff.mp hlJ).2 hvl hq hqv hql
  have hDRows (v : Fin 67) (hv : v ∈ D) : ∃ R : Finset (Fin 67), R ⊆ (lows H).filter (Bare G v) ∧
      5 ≤ R.card ∧ ∀ l ∈ R, ∀ q ∈ D, Bare G q l → q = v :=
    rank_twelve_no_eight_all_nine_six_a_d_retained ctx hH hAlpha hSp hB hwH hw3 hPart hD6 hv hD hA2 hReg
  let R (v : Fin 67) := if ha : v ∈ A then Classical.choose (hARows v ha)
    else if hd : v ∈ D then Classical.choose (hDRows v hd) else ∅
  have hAGet (v : Fin 67) (hv : v ∈ A) := Classical.choose_spec (hARows v hv)
  have hDGet (v : Fin 67) (hv : v ∈ D) := Classical.choose_spec (hDRows v hv)
  have hRow (v : Fin 67) (hv : v ∈ A ∪ D) : R v ⊆ (lows H).filter (Bare G v) ∧ 5 ≤ (R v).card := by
    rcases mem_union.mp hv with ha | hd
    · simpa only [R, dif_pos ha] using And.intro (hAGet v ha).1 (hAGet v ha).2.1
    · have ha : v ∉ A := fun h => disjoint_left.mp hAD h hd
      simpa only [R, dif_neg ha, dif_pos hd] using And.intro (hDGet v hd).1 (hDGet v hd).2.1
  have hSeparate : ((A ∪ D : Finset (Fin 67)) : Set (Fin 67)).PairwiseDisjoint R := by
    intro x hx y hy hxy
    change x ∈ A ∪ D at hx
    change y ∈ A ∪ D at hy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    have hxl := (mem_filter.mp ((hRow x hx).1 hlx)).2
    have hyl := (mem_filter.mp ((hRow y hy).1 hly)).2
    by_cases hxA : x ∈ A
    · have hlx' : l ∈ Classical.choose (hARows x hxA) := by simpa only [R, dif_pos hxA] using hlx
      exact hxy.symm ((hAGet x hxA).2.2 l hlx' y ((mem_union.mp hy).elim (fun h => hAH h) (fun h => hDH h)) hyl)
    · have hxD := (mem_union.mp hx).resolve_left hxA
      by_cases hyA : y ∈ A
      · have hly' : l ∈ Classical.choose (hARows y hyA) := by simpa only [R, dif_pos hyA] using hly
        exact hxy ((hAGet y hyA).2.2 l hly' x (hDH hxD) hxl)
      · have hyD := (mem_union.mp hy).resolve_left hyA
        have hlx' : l ∈ Classical.choose (hDRows x hxD) := by simpa only [R, dif_neg hxA, dif_pos hxD] using hlx
        exact hxy.symm ((hDGet x hxD).2.2 l hlx' y hyD hyl)
  have hCap : ((A ∪ D).biUnion R).card ≤ (lows H).card := by
    apply card_le_card
    intro l hl
    obtain ⟨v, hv, hlv⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp ((hRow v hv).1 hlv)).1
  rw [card_biUnion hSeparate] at hCap
  have he := sum_le_sum (s := A ∪ D) (f := fun _ => (5 : ℕ)) (g := fun v => (R v).card)
    (fun v hv => (hRow v hv).2)
  rw [sum_const, smul_eq_mul, card_union_of_disjoint hAD, hA6, hD6] at he
  have hL : (lows H).card = 54 := by simp [lows, card_sdiff_of_subset (subset_univ H), hH]
  omega

#print axioms rank_twelve_no_eight_all_nine_six_a_impossible
end Erdos151.Order67
