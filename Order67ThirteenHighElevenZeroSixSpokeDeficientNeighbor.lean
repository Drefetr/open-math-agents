import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! A six-spoke grade-eight neighbor of a low-spoke hub has no nonbare low edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)

open Classical in
theorem rank_eleven_six_spoke_eight_six_low_edges_bare_near_deficient
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hp : p ∈ H) (hp2 : spokes G H p ≤ 2)
    (hup : Bare G u p) (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6)
    {v : Fin 67} (hv : v ∉ H) (hAdj : G.Adj u v) : Bare G u v := by
  by_contra hn
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hn (mem_filter.mp h).2
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hI9 : I.card = 9 := by rw [card_insert_of_notMem hvA,hA8]
  have hI : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,hAdj.symm,hvx⟩)
  have hAI : A ⊆ I := subset_insert _ _
  have hP : p ∈ I := hAI (mem_filter.mpr ⟨mem_univ _,hup⟩)
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hS2 : (I ∩ H).card = 2 := by
    have he : I ∩ H = A ∩ H := by
      ext x
      simp only [I,mem_inter,mem_insert]
      exact ⟨fun ⟨h,hx⟩ => ⟨h.resolve_left (fun e => hv (e ▸ hx)),hx⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
    rw [he]
    omega
  have hAL : (A \ H).card = 6 := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hLo : 6 ≤ bareContacts G (I \ H) u := hAL ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAI (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩)
  have hRaw (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (huJ : u ∉ J) :
      effective G J + (bareContacts G J u - 2) ≤ 5 * J.card + 5 * (J ∩ H).card := by
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 10) (fun x hx => hGrade x (mem_inter.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi
    have hB := c.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    omega
  have hKeep (J : Finset (Fin 67)) (m : ℕ) (hLost : (I \ J).card ≤ m) :
      8 ≤ bareContacts G J u + m := by
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hAI)).trans hLost
    have hPart := card_inter_add_card_sdiff A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at h
    omega
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLoc
    have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
    have hf : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLoc hI9
    have hr := hRaw I hI huI
    have hk := hKeep I 0 (by simp)
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by rw [hStep.size,hI9]
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hLoJ := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := u) 1 hStep.lost
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp hDef hu hJ hJ10 (by omega)
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hr := hRaw J hJ huJ
  have hk := hKeep J 1 hStep.lost
  have hWidth4 : (J ∩ H).card = 4 := by omega
  have hpJ : p ∈ J := by
    by_contra hn
    have hSub : (J ∩ H) ∩ I ⊆ (I ∩ H).erase p := by
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp (mem_inter.mp hx).1
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hxJ),mem_inter.mpr ⟨(mem_inter.mp hx).2,hxH⟩⟩
    have hPart := card_sdiff_add_card_inter (J ∩ H) I
    have hLostHigh := card_le_card hSub
    rw [card_erase_of_mem (mem_inter.mpr ⟨hP,hp⟩),hS2] at hLostHigh
    have hNew := (card_le_card (sdiff_subset_sdiff_left I (inter_subset_left : J ∩ H ⊆ J))).trans
      (enlargement_chain_bounds hChain).2.2
    omega
  let S := J ∩ H
  let d (x : Fin 67) := 6 - spokes G H x
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ,hp⟩
  have hD := single_le_sum (s := S) (f := d) (fun _ _ => Nat.zero_le _) hpS
  have hCap := c.marked_budget hJ (mem_sdiff.mpr ⟨hu,huJ⟩)
  have hd := rank_eleven_six_spoke_deficit (I := J) hSp
  change spokeDeficit G H J = 2 * (J ∩ H).card + ∑ x ∈ S, d x at hd
  have hSum := sum_erase_add S d hpS
  have hdp : 4 ≤ d p := by change 4 ≤ 6 - spokes G H p; omega
  have hZ : ∑ x ∈ S.erase p, d x = 0 := by omega
  have hHi9 (x : Fin 67) (hx : x ∈ S.erase p) : bareDegree G x ≤ 9 := by
    have hMini := single_le_sum (s := S.erase p) (f := d) (fun _ _ => Nat.zero_le _) hx
    have hb := hDef x (mem_inter.mp (mem_of_mem_erase hx)).2
    change bareDegree G x ≤ 9 + d x at hb
    omega
  have hHi := sum_le_sum (s := S.erase p) (f := bareDegree G) (g := fun _ => 9) hHi9
  have hS4 : S.card = 4 := hWidth4
  rw [sum_const,smul_eq_mul,card_erase_of_mem hpS,hS4] at hHi
  have hPart := sum_erase_add S (bareDegree G) hpS
  have hp10 := hGrade p hp
  have hRawCap := c.raw_partition_bound J
  have hCard := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCard
  change _ ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  have hRawJ := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRawJ
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  omega

#print axioms rank_eleven_six_spoke_eight_six_low_edges_bare_near_deficient
end Erdos151.Order67
