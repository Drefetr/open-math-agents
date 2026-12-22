import Order67ThirteenHighElevenTwoGradeCaps
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Two centred excesses exclude a bare-ten successor at a (10,5) anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_p_five_blocked_successor_impossible
    {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2)
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5)
    (hq : q ∈ H) (hpq : p ≠ q)
    (hRow9 : ∀ x ∈ H.filter (Bare G p), bareDegree G x ≤ 9)
    (hM4 : 4 ≤ M.card) (hM : M ⊆ H.filter (Bare G p))
    (hMq : ∀ x ∈ M, Bare G q x)
    (hBlocked : ∀ x ∈ H, bareDegree G x = 10 → x ≠ p → x ≠ q →
      ∃ y ∈ M, Bare G x y) : False := by
  let U := isolates G H
  let A := bareRow G p
  let L := A \ H
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  obtain ⟨hGrade,hTen⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  have hpU : p ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hA5 : (A ∩ H).card = 5 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hh
    omega
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hNot : ¬OrdinaryLocal G A := by
    intro hl
    have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hl hA10
    have hAll : bareContacts G A p = 10 := by
      have he : A.filter (Bare G p) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G p)).card = 10
      rw [he,hA10]
    have hHi := sum_le_sum (s := A ∩ H) (g := fun _ => 9)
      (fun x hx => hRow9 x (mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩))
    have hLo := sum_le_sum (s := A \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSplit
    have hCards := card_sdiff_add_card_inter A H
    have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p,hpA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ x ∈ A, bareDegree G x) = effective G A + _ at hRaw
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hNot
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hJ11 : J.card = 11 := by rw [hStep.size,hA10]
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hLost := hStep.lost
  have hr : 4 ≤ bareContacts G (J \ H) p := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ 1 at hLostL
    have hPart := card_sdiff_add_card_inter L J
    change (L \ J).card + (L ∩ J).card = L.card at hPart
    have hs : L ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have h := card_le_card hs
    change (L ∩ J).card ≤ bareContacts G (J \ H) p at h
    omega
  have hTot : 9 ≤ bareContacts G J p := by
    have hPart := card_sdiff_add_card_inter A J
    have hs : A ∩ J ⊆ J.filter (Bare G p) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hs
    change (A ∩ J).card ≤ bareContacts G J p at hh
    omega
  have hpJ : p ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) p)
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hp,hpJ⟩)
  let k := (J ∩ U).card
  let δ := sevenDeficit G H J
  let B := ∑ v ∈ J, bareDegree G v
  let P := (J ∩ H).filter fun x => bareDegree G x = 10
  change effective G J + bareContacts G (J \ H) p + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if p ∈ U then 2 else 0) at hMark
  rw [show U.card = 2 from hTwo,if_neg hpU] at hMark
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p,hpJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  obtain ⟨hCap,hDef,_⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hGrade hTen
  change B + k ≤ 5 * J.card + 4 * (J ∩ H).card + P.card at hCap
  change 2 * P.card ≤ δ at hDef
  have hK := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rw [show U.card = 2 from hTwo] at hK
  change k ≤ 2 at hK
  have hk1 : 1 ≤ k := by omega
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have ht7 : (J ∩ H).card = 7 := by omega
  have hOld := (enlargement_chain_of_full_high_gain (H := H) hChain (by
    change (J ∩ H).card = (A ∩ H).card + 2 * 1
    rw [ht7,hA5])).1
  have hMJ : M ⊆ J := fun x hx =>
    hOld (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hM hx)).2⟩,(mem_filter.mp (hM hx)).1⟩)
  have hqJ : q ∉ J := by
    intro hqJ
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by omega)
    exact hJ hqJ (hMJ hx) (hMq x hx).1.ne (hMq x hx).1
  have hP : P.card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨hxJ,hxH⟩,hx10⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    have hxp : x ≠ p := fun e => hpJ (e ▸ hxJ)
    have hxq : x ≠ q := fun e => hqJ (e ▸ hxJ)
    obtain ⟨y,hy,hxy⟩ := hBlocked x hxH hx10 hxp hxq
    exact hJ hxJ (hMJ hy) hxy.1.ne hxy.1
  have hq4 : 4 ≤ bareContacts G J q := by
    have hs : M ⊆ J.filter (Bare G q) := fun x hx => mem_filter.mpr ⟨hMJ hx,hMq x hx⟩
    exact hM4.trans (card_le_card hs)
  have hDouble := effective_sum_add_two_excess_le_bare_sum hJ hpJ hqJ hpq
  change effective G J + (bareContacts G J p - 2) + (bareContacts G J q - 2) ≤ B at hDouble
  omega

#print axioms rank_eleven_two_eights_p_five_blocked_successor_impossible
end Erdos151.Order67
