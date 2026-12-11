import Order67ThirteenHighElevenUniqueSmallHubOneSpokeTwoTensRow
/-! A one-spoke unique hub has no independent pair of exterior tens. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_one_spoke_no_two_exterior_tens
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp1 : spokes G H p = 1)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hqW : q ∈ H \ insert p (H.filter (Bare G p))) (hq10 : bareDegree G q = 10)
    (hyW : y ∈ H \ insert p (H.filter (Bare G p))) (hy10 : bareDegree G y = 10)
    (hqy : q ≠ y) : False := by
  let S := H.filter (Bare G p)
  let A := bareRow G q
  obtain ⟨hq4,_,hX6,_,hOldSp⟩ := rank_eleven_unique_small_hub_one_spoke_two_tens_row
    c hH hAlpha hpH hp11 hp1 hUnique hWind hqW hq10 hyW hy10 hqy
  have hqH := (mem_sdiff.mp hqW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G q p := by
    intro h
    have hr : Bare G p q := ⟨h.1.symm,fun ⟨z,hzp,hzq⟩ => h.2 ⟨z,hzq,hzp⟩⟩
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,hr⟩))
  have hOld : A ∩ H ⊆ S := by
    have hh := (rank_eleven_unique_small_hub_independent_exterior_general_contacts
      c hH hAlpha hpH hp11 (by omega) hUnique hWind hqW).1
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    exact (mem_filter.mp (hh (mem_filter.mpr ⟨hxH,hqx⟩))).1
  have hOld9 : ∀ x ∈ S, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hxp : x ≠ p := (mem_filter.mp hx).2.1.ne.symm
    have hh := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hx
    omega
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card q).trans hq10
  have hAH6 : (A ∩ H).card = 6 := by
    have heq : A ∩ H = H.filter (Bare G q) := by ext x; simp [A,bareRow,and_comm]
    rw [heq]
    exact hX6
  have hAL4 : (A \ H).card = 4 := by have hh := card_sdiff_add_card_inter A H; omega
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent q
  have hpA : p ∉ A := fun h => hNotP (mem_filter.mp h).2
  have hqA : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLocal hA10
    have hQC : bareContacts G A q = 10 := by
      have heq : A.filter (Bare G q) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G q)).card = 10
      rw [heq,hA10]
    have hPC : 6 ≤ bareContacts G A p := by
      have hSub : A ∩ H ⊆ A.filter (Bare G p) := fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (hOld hx)).2⟩
      have hh := card_le_card hSub
      change (A ∩ H).card ≤ bareContacts G A p at hh
      omega
    have hpq : p ≠ q := Ne.symm hqp
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ univ \ A :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hqA⟩))
    have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hpq),sum_singleton] at hEx
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hHi : (∑ x ∈ A ∩ H, bareDegree G x) ≤ 9 * (A ∩ H).card := by
      have hh := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 9) (fun x hx => hOld9 x (hOld hx))
      simpa [Nat.mul_comm] using hh
    have hLo : (∑ x ∈ A \ H, bareDegree G x) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSplit
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hRet := card_sdiff_add_card_inter A J
  have hSub : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hc := card_le_card hSub
  change _ ≤ bareContacts G J q at hc
  have hqJ : q ∉ J := by
    intro hqJ
    have hp : 0 < (J.filter (Bare G q)).card := by change 0 < bareContacts G J q; omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hb := (mem_filter.mp hx).2
    exact hJ hqJ (mem_filter.mp hx).1 hb.1.ne hb.1
  have hLostHigh := card_le_card (sdiff_subset_sdiff_left J (inter_subset_left : A ∩ H ⊆ A))
  have hRetHigh := card_sdiff_add_card_inter (A ∩ H) J
  have hRet5 : 5 ≤ ((A ∩ H) ∩ J).card := by omega
  have hLostLow := card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))
  have hRetLow := card_sdiff_add_card_inter (A \ H) J
  have hLowSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G q) := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLowCard := card_le_card hLowSub
  change _ ≤ bareContacts G (J \ H) q at hLowCard
  have hLow3 : 3 ≤ bareContacts G (J \ H) q := by omega
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ z ∈ H, ¬ G.Adj x z := by rw [hEmpty]; simp
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hqH,hqJ⟩)
  simp [hEmpty,hJ11] at hMark
  change effective G J + bareContacts G (J \ H) q + sevenDeficit G H J ≤ 81 at hMark
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  let R := (A ∩ H) ∩ J
  have hDefEach : ∀ x ∈ R, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxAH := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hxAH).2
    have hqx := (mem_filter.mp (mem_inter.mp hxAH).1).2
    have hh := hOldSp x (mem_filter.mpr ⟨hxH,hqx⟩)
    omega
  have hDefR : R.card ≤ ∑ x ∈ R, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hDefEach
    simpa using hh
  have hRsub : R ⊆ J ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩
  have hDefSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hRsub (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ R, (7 - spokes G H x)) ≤ sevenDeficit G H J at hDefSub
  change 5 ≤ R.card at hRet5
  omega
#print axioms rank_eleven_unique_small_hub_one_spoke_no_two_exterior_tens
end Erdos151.Order67
