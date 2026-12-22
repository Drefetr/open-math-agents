import Order67ThirteenHighElevenZeroSixSpokeNearFiveObstruction

/-! Width-three extensions and width-two low-pair swaps around type-(8,6) fail. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_near_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hv : v ∈ H) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hShape : ((I ∩ H).card ≤ 3 ∧ 8 ≤ bareContacts G I v ∧ 6 ≤ bareContacts G (I \ H) v) ∨
      ((I ∩ H).card ≤ 2 ∧ 7 ≤ bareContacts G I v ∧ 5 ≤ bareContacts G (I \ H) v)) : False := by
  have hLocalBound (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hvJ : v ∉ J) :
      effective G J + (bareContacts G J v - 2) ≤ 5 * J.card + 4 * (J ∩ H).card := by
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi
    have hPart := card_sdiff_add_card_inter J H
    have hBound := c.raw_partition_bound J
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v,hvJ⟩)
    omega
  have hLow : 5 ≤ bareContacts G (I \ H) v := by rcases hShape with h|h <;> omega
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLoc
    have hf : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLoc hI9
    have hBound := hLocalBound I hI hvI
    rcases hShape with h|h <;> obtain ⟨hW,hC,hL⟩ := h <;> omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by rw [hStep.size,hI9]
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hLowJ := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := v) 1 hStep.lost
  let R := I.filter (Bare G v)
  have hRI : R ⊆ I := filter_subset _ _
  have hLost := (card_le_card (sdiff_subset_sdiff_left J hRI)).trans hStep.lost
  have hPart := card_inter_add_card_sdiff R J
  have hSub : R ∩ J ⊆ J.filter (Bare G v) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hRetJ := card_le_card hSub
  change (R ∩ J).card ≤ bareContacts G J v at hRetJ
  change (R ∩ J).card + (R \ J).card = bareContacts G I v at hPart
  rcases hShape with ⟨hW,hC,hL⟩ | ⟨hW,hC,hL⟩
  · exact rank_eleven_six_spoke_no_nine_six_near_five_ten_impossible
      c hH hAlpha hSp hGrade hNo hv hJ hJ10 (by omega) (by omega) (by omega)
  · have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
      (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hv hJ hJ10 (by omega)
    have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
    have hb := hLocalBound J hJ hvJ
    omega

#print axioms rank_eleven_six_spoke_no_nine_six_near_nine_impossible
end Erdos151.Order67
