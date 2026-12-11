import Order67ThirteenHighElevenZeroUniqueThreeNoAOldTenExterior

/-! The no-A old row at the unique three-spoke hub has no grade-ten spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_A_no_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hs : s ∈ H.filter (Bare G p)) : bareDegree G s ≠ 10 := by
  intro hs10
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G s
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  obtain ⟨hs5,hFull,_⟩ := rank_eleven_zero_unique_three_old_ten_full_exterior
    c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10
  have hExt := rank_eleven_zero_unique_three_no_A_old_ten_exterior_grade_le_eight
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA hs hs10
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
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _,hsp⟩
  have hpW : p ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hA5 : (A ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change (A ∩ H).card + spokes G H s = bareDegree G s at h
    omega
  have hHigh : A ∩ H = insert p W := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mpr ⟨hpA,hpH⟩)
        (fun v hv => mem_inter.mpr ⟨hFull hv,(mem_sdiff.mp hv).1⟩)
    · rw [card_insert_of_notMem hpW,hW4,hA5]
  have hLow5 : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hLoCap (B : Finset (Fin 67)) :
      (∑ v ∈ B \ H, bareDegree G v) ≤ 5 * (B \ H).card := by
    have h := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    simpa [sum_const,smul_eq_mul,Nat.mul_comm] using h
  have hSum (B : Finset (Fin 67)) :
      (∑ v ∈ B \ H, bareDegree G v) + (∑ v ∈ B ∩ H, bareDegree G v) =
        ∑ v ∈ B, bareDegree G v := by
    have h := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rwa [sdiff_inter_self_left] at h
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hEff := effective_floor_at_local_ten c.fourFree c.no14 hInd hLocal hA10
    change 63 ≤ effective G A at hEff
    have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hCon : bareContacts G A s = 10 := by
      have hSame : A.filter (Bare G s) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G s)).card = 10
      rw [hSame,hA10]
    have hEx := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    change (∑ v ∈ A, bareDegree G v) = effective G A +
      ∑ v ∈ univ \ A, (bareContacts G A v - 2) at hRaw
    have hW := sum_le_sum (s := W) (f := bareDegree G) (g := fun _ => 8) (fun v hv => hExt v hv)
    rw [sum_const,smul_eq_mul,hW4] at hW
    have hAHigh := hSum A
    rw [hHigh,sum_insert hpW,hp11] at hAHigh
    have hLow := hLoCap A
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hInd hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hPart := card_sdiff_add_card_inter A J
  have hSubA : A ∩ J ⊆ J.filter (Bare G s) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hCon := card_le_card hSubA
  change _ ≤ bareContacts G J s at hCon
  have hS9 : 9 ≤ bareContacts G J s := by omega
  have hsJ : s ∉ J := by
    intro h
    have hPos : 0 < (J.filter (Bare G s)).card := by change 0 < bareContacts G J s; omega
    obtain ⟨v,hv⟩ := card_pos.mp hPos
    have hb := (mem_filter.mp hv).2
    exact hJ h (mem_filter.mp hv).1 hb.1.ne hb.1
  have hLSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G s) := by
    intro v hv
    obtain ⟨hvA,hvH⟩ := mem_sdiff.mp (mem_inter.mp hv).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvH⟩,(mem_filter.mp hvA).2⟩
  have hLCon := card_le_card hLSub
  change _ ≤ bareContacts G (J \ H) s at hLCon
  have hLLost := card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))
  have hLP := card_sdiff_add_card_inter (A \ H) J
  have hS4 : 4 ≤ bareContacts G (J \ H) s := by omega
  have hJLoc := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLoc hJ11
  change 74 ≤ effective G J at hEff
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ v ∈ isolates G H, ∀ w ∈ H, ¬ G.Adj v w := by rw [hEmpty]; simp
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hsH,hsJ⟩)
  simp [hEmpty,hJ11] at hBudget
  change effective G J + bareContacts G (J \ H) s + sevenDeficit G H J ≤ 81 at hBudget
  have hpJ : p ∉ J := by
    intro h
    have hOne := single_le_sum (s := J ∩ H) (f := fun v => 7 - spokes G H v)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨h,hpH⟩)
    change 7 - spokes G H p ≤ sevenDeficit G H J at hOne
    omega
  have hRet : W ⊆ J := by
    intro v hv
    by_contra h
    have hpv : p ≠ v := fun he => hpW (he.symm ▸ hv)
    have hPair : ({p,v} : Finset (Fin 67)) ⊆ A \ J :=
      insert_subset (mem_sdiff.mpr ⟨hpA,hpJ⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hFull hv,h⟩))
    have hCard := card_le_card hPair
    rw [card_pair hpv] at hCard
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
  have hGrade : ∀ v ∈ J ∩ H, bareDegree G v ≤ 9 := by
    intro v hv
    obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
    have hvp : v ≠ p := fun he => hpJ (he ▸ hvJ)
    have hCap := hUnique v hvH hvp
    by_contra! h
    have hv10 : bareDegree G v = 10 := by omega
    have hvS : v ∈ S := by
      by_contra hn
      have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hn⟩
      have := hExt v hvW
      omega
    have hRow := (rank_eleven_zero_unique_three_old_ten_full_exterior
      c hH hAlpha hZero hpH hp11 hp3 hUnique hvS hv10).2.1
    have hvw := (mem_filter.mp (hRow hw)).2
    exact hJ hvJ (hRet hw) hvw.1.ne hvw.1
  have hWidth := enlargement_chain_high_count (H := H)
    (show EnlargementChain A J 1 from .step hStep.size hStep.lost (.refl J))
  have hPLost : 0 < ((A ∩ H) \ J).card := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpA,hpH⟩,hpJ⟩⟩
  have hHi := sum_le_sum (s := J ∩ H) (f := bareDegree G) (g := fun _ => 9) hGrade
  rw [sum_const,smul_eq_mul] at hHi
  have hLo := hLoCap J
  have hSumJ := hSum J
  have hNJ := card_sdiff_add_card_inter J H
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ v ∈ univ \ J, (bareContacts G J v - 2) at hRaw
  omega

#print axioms rank_eleven_zero_unique_three_no_A_no_old_ten
end Erdos151.Order67
