import Order67ThirteenHighElevenTwoElevenStar
import Order67ThirteenHighElevenIsolatedShortage

/-! An omitted nonisolated high needs a seven-spoke crossing from the grade-eleven row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_crossing
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    let U := isolates G H
    let S := H.filter (Bare G p)
    let W := (H \ insert p U) \ S
    2 ≤ spokes G H p →
    ∃ s ∈ S, ∃ w ∈ W, bareDegree G s = 9 ∧ spokes G H s = 7 ∧
      Bare G s w ∧ H.filter (Bare G s) = {p,w} := by
  intro U S W hp2
  let I := bareRow G p
  obtain ⟨hpU,hSX,_,hW,_,_⟩ := rank_eleven_two_eights_grade_eleven_high_split c hH hAlpha hTwo hp hp11
  change W.card + 1 = spokes G H p at hW
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
  have hJ : G.IsIndepSet I := TwelveHighUpper.bare_row_independent p
  have hn : I.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hLoc := ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc hn
  have hpI : p ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hIS : I ∩ H = S := by ext x; simp [I,S,bareRow,and_comm]
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hIU : I ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hIso x (mem_inter.mp hx).2 p hp (mem_filter.mp (mem_inter.mp hx).1).2.1.symm
  have hWrow (x : Fin 67) (hx : x ∈ W) : x ∈ H ∧ x ≠ p ∧ x ∉ U ∧ x ∉ I := by
    obtain ⟨⟨hxH,hxU⟩,hxS⟩ := (mem_sdiff.mp hx).imp_left mem_sdiff.mp
    refine ⟨hxH,fun h => hxU (mem_insert.mpr (Or.inl h)),fun h => hxU (mem_insert_of_mem h),?_⟩
    intro h
    exact hxS (hIS ▸ mem_inter.mpr ⟨h,hxH⟩)
  obtain ⟨hwH,hwp,_,_⟩ := hWrow w hw
  have hZ : W ⊆ (H \ I).erase p := by
    intro x hx
    obtain ⟨hxH,hxp,_,hxI⟩ := hWrow x hx
    exact mem_erase.mpr ⟨hxp,mem_sdiff.mpr ⟨hxH,hxI⟩⟩
  have hDis : Disjoint W U := Finset.disjoint_left.mpr fun x hx => (hWrow x hx).2.2.1
  have hMark := rank_eleven_isolated_marked_budget_with_omitted_shortages c hH hIso hJ
    (mem_sdiff.mpr ⟨hp,hpI⟩) hZ hDis
  have hRet : bareContacts G (I \ H) p = spokes G H p := by
    unfold bareContacts spokes lows
    congr 1
    ext x
    simp [I,bareRow,and_comm]
  rw [hRet,hIS,hTwo,hn,hIU,card_empty,if_neg hpU] at hMark
  let δ := sevenDeficit G H I
  have hShort := single_le_sum (s := W) (f := fun y => 2 - bareContacts G S y)
    (fun _ _ => Nat.zero_le _) hw
  have hFind : ∃ s ∈ S, spokes G H s = 7 ∧ Bare G s w := by
    by_contra! hNo
    have hEach (s : Fin 67) (hs : s ∈ S.filter (Bare G w)) :
        1 ≤ 7 - spokes G H s := by
      obtain ⟨hsS,hws⟩ := mem_filter.mp hs
      have hss := mem_filter.mp hsS
      have hsU : s ∉ U := fun he => (mem_sdiff.mp (hSX hsS)).2 (mem_insert_of_mem he)
      have hs8 : spokes G H s ≠ 8 := fun he => hsU (mem_filter.mpr ⟨hss.1,he⟩)
      have hsw : Bare G s w := ⟨hws.1.symm,fun ⟨z,hzs,hzw⟩ => hws.2 ⟨z,hzw,hzs⟩⟩
      have hs7 : spokes G H s ≠ 7 := fun he => hNo s hsS he hsw
      have := c.spokesCap s hss.1
      omega
    have hSum := sum_le_sum (f := fun _ => 1) hEach
    rw [sum_const,smul_eq_mul,mul_one] at hSum
    change bareContacts G S w ≤ _ at hSum
    have hLe := sum_le_sum_of_subset_of_nonneg (f := fun s => 7 - spokes G H s)
      (filter_subset (Bare G w) S) (fun _ _ _ => Nat.zero_le _)

    have hD : δ = ∑ s ∈ S, (7 - spokes G H s) := by
      change (∑ s ∈ I ∩ H, (7 - spokes G H s)) = _
      rw [hIS]
    have hLeδ := hLe.trans_eq hD.symm
    have hRet2 : 2 ≤ bareContacts G (I \ H) p := hRet.symm ▸ hp2
    change _ + δ + _ + _ + _ ≤ _ at hMark
    omega
  obtain ⟨s,hs,hs7,hsw⟩ := hFind
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hSub : ({p,w} : Finset (Fin 67)) ⊆ H.filter (Bare G s) :=
    insert_subset (mem_filter.mpr ⟨hp,hsp⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hwH,hsw⟩))
  have hCard := card_le_card hSub
  rw [card_pair hwp.symm] at hCard
  change 2 ≤ bareContacts G H s at hCard
  have hCap := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha hsH (by omega : spokes G H s ≠ 8)
  have hCut := bareContacts_partition (G := G) (I := univ) (H := H) s
  rw [univ_inter] at hCut
  change spokes G H s + bareContacts G H s = bareDegree G s at hCut
  have h9 : bareDegree G s = 9 := by omega
  have he := eq_of_subset_of_card_le hSub (by
    change bareContacts G H s ≤ ({p,w} : Finset (Fin 67)).card
    rw [card_pair hwp.symm]
    omega)
  exact ⟨s,hs,w,hw,h9,hs7,hsw,he.symm⟩

#print axioms rank_eleven_two_eights_grade_eleven_crossing
end Erdos151.Order67
