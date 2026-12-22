import Order67ThirteenHighElevenUniqueSmallHubExteriorOverlap
/-! With a one-spoke hub, two exterior tens cannot include a ten-five high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_one_spoke_two_exterior_tens_no_R
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp1 : spokes G H p = 1)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hqW : q ∈ H \ insert p (H.filter (Bare G p))) (hq10 : bareDegree G q = 10)
    (hyW : y ∈ H \ insert p (H.filter (Bare G p))) (hy10 : bareDegree G y = 10)
    (hqy : q ≠ y) (hq5 : spokes G H q = 5) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G q
  have hqH := (mem_sdiff.mp hqW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hW2 : W.card = 2 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWpair : W = {q,y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hqW (singleton_subset_iff.mpr hyW)
    · rw [card_pair hqy,hW2]
  have hNotP : ¬ Bare G q p := by
    intro h
    have hr : Bare G p q := ⟨h.1.symm,fun ⟨z,hzp,hzq⟩ => h.2 ⟨z,hzq,hzp⟩⟩
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,hr⟩))
  have hOld : A ∩ H ⊆ S := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hqx := (mem_filter.mp hxA).2
    by_contra hxS
    have hxp : x ≠ p := fun he => hNotP (he ▸ hqx)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
    exact hWind hqW hxW hqx.1.ne hqx.1
  have hOld9 : ∀ x ∈ S, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hxp : x ≠ p := (mem_filter.mp hx).2.1.ne.symm
    have hh := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hx
    omega
  have hRawCap (B : Finset (Fin 67)) (hHigh : ∀ x ∈ B ∩ H, bareDegree G x ≤ 9) :
      (∑ x ∈ B, bareDegree G x) ≤ 5 * B.card + 4 * (B ∩ H).card := by
    have hHi : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 9 * (B ∩ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := B ∩ H) hHigh
    have hLo : (∑ x ∈ B \ H, bareDegree G x) ≤ 5 * (B \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter B H
    omega
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card q).trans hq10
  have hA5 : (A ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at h
    omega
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent q
  have hpA : p ∉ A := fun h => hNotP (mem_filter.mp h).2
  have hqA : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPContacts (B : Finset (Fin 67)) (hKeep : (A ∩ H) ∩ B ⊆ B) :
      ((A ∩ H) ∩ B).card ≤ bareContacts G B p := by
    apply card_le_card
    intro x hx
    have hxAH := (mem_inter.mp hx).1
    have hxS := hOld hxAH
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp hxS).2⟩
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLoc hA10
    have hQC : bareContacts G A q = 10 := by
      have heq : A.filter (Bare G q) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G q)).card = 10
      rw [heq,hA10]
    have hPC : 5 ≤ bareContacts G A p := by
      have hh := hPContacts A inter_subset_right
      have heq : (A ∩ H) ∩ A = A ∩ H := inter_eq_left.mpr inter_subset_left
      rw [heq,hA5] at hh
      exact hh
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ univ \ A :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hqA⟩))
    have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    have hpq : p ≠ q := Ne.symm hqp
    rw [sum_insert (by simpa using hpq),sum_singleton] at hEx
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hCap := hRawCap A (by
      intro x hx; exact hOld9 x (hOld hx))
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hKeepCard := card_sdiff_add_card_inter (A ∩ H) J
  have hLostSub : (A ∩ H) \ J ⊆ A \ J := sdiff_subset_sdiff_left J inter_subset_left
  have hLostHigh := card_le_card hLostSub
  have hPC := hPContacts J inter_subset_right
  have hPC4 : 4 ≤ bareContacts G J p := by omega
  have hpJ : p ∉ J := by
    intro hpJ
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((A ∩ H) ∩ J).card by omega)
    have hpx := (mem_filter.mp (hOld (mem_inter.mp hx).1)).2
    exact hJ hpJ (mem_inter.mp hx).2 hpx.1.ne hpx.1
  have hPart := card_sdiff_add_card_inter A J
  have hSub : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hC := card_le_card hSub
  change _ ≤ bareContacts G J q at hC
  have hQC : 9 ≤ bareContacts G J q := by omega
  have hqJ : q ∉ J := by
    intro hqJ
    have hp : 0 < (J.filter (Bare G q)).card := by change 0 < bareContacts G J q; omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hb := (mem_filter.mp hx).2
    exact hJ hqJ (mem_filter.mp hx).1 hb.1.ne hb.1
  have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hqJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  have hpq : p ≠ q := Ne.symm hqp
  rw [sum_insert (by simpa using hpq),sum_singleton] at hEx
  have hyJ : y ∉ J := by
    intro hyJ
    have hOverlap := rank_eleven_unique_small_hub_one_spoke_exterior_tens_overlap
      c hH hAlpha hpH hp11 hp1 hUnique hWind hqW hq10 hyW hy10
    have hSub : (H.filter (Bare G q)) ∩ (H.filter (Bare G y)) ⊆ A \ J := by
      intro z hz
      have hzq := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzy := (mem_filter.mp (mem_inter.mp hz).2).2
      have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _,hzq⟩
      have hzJ : z ∉ J := fun hzJ => hJ hyJ hzJ hzy.1.ne hzy.1
      exact mem_sdiff.mpr ⟨hzA,hzJ⟩
    have hh := card_le_card hSub
    omega
  have hJGrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    by_cases hxS : x ∈ S
    · exact hOld9 x hxS
    · have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      have : x = q ∨ x = y := by
        have hh : x ∈ ({q,y} : Finset (Fin 67)) := hWpair ▸ hxW
        simpa using hh
      rcases this with rfl | rfl
      · exact (hqJ hxJ).elim
      · exact (hyJ hxJ).elim
  have hCap := hRawCap J hJGrade
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have hSeven : (J ∩ H).card = 7 := by omega
  have hKeep : (A ∩ H) \ J = ∅ := by apply card_eq_zero.mp; omega
  rw [hKeep,card_empty] at hKeepCard
  have hPC5 : 5 ≤ bareContacts G J p := by omega
  omega
#print axioms rank_eleven_unique_small_hub_one_spoke_two_exterior_tens_no_R
end Erdos151.Order67
