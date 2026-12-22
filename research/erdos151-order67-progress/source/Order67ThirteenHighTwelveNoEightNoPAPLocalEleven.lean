import Order67ThirteenHighTwelveNoEightNoPAUniqueTen

/-! Without P-A edges, the unique P has a seven-high local eleven successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_no_p_a_edges_p_local_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 7 ∧ (bareRow G p ∩ H) ⊆ J ∧
      4 ≤ bareContacts G (J \ H) p ∧ 9 ≤ bareContacts G J p := by
  let B := bareRow G p
  have h5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hB : G.IsIndepSet B := bare_row_independent p
  have hB10 : B.card = 10 := (bare_row_card p).trans hp10
  have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hB5 : (B ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hc
    omega
  have hRet : bareContacts G (B \ H) p = 5 := by
    have he : bareContacts G (B \ H) p = spokes G H p := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext z
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B p = 10 := by
    change (B.filter (Bare G p)).card = 10
    have he : B.filter (Bare G p) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB10]
  have hOtherGrade : ∀ z ∈ H, z ≠ p → bareDegree G z ≤ 9 := by
    intro z hz hzp
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hz
    by_contra hn
    have hz10 : bareDegree G z = 10 := by omega
    have he := rank_twelve_no_eight_no_p_a_edges_unique_grade_ten c hH hAlpha hSpokes hpH hp10 hz hz10 hvH hv9 hv7 hNo
    exact hzp he.symm
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
    have hHigh := sum_le_sum (s := B ∩ H) (fun z hz => hOtherGrade z (mem_inter.mp hz).2
      (fun he => hpB (he ▸ (mem_inter.mp hz).1)))
    rw [sum_const, smul_eq_mul] at hHigh
    have hLow := sum_le_sum (s := B \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter B H
    have hPart := sum_sdiff (f := fun z => bareDegree G z) (show B ∩ H ⊆ B from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    have hEx := single_le_sum (s := univ \ B) (f := fun z => bareContacts G B z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpB⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hDrop := low_contacts_drop_at_most_one (H := H) p hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) p hStep
  simp only [sdiff_empty] at hAllDrop
  have hJRet : 4 ≤ bareContacts G (J \ H) p := by omega
  have hJAll : 9 ≤ bareContacts G J p := by omega
  have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  have hJLocal := retained_contacts_local_of_successor_cap hpH hJ (k := 2) (by omega)
    (fun K hK hKsize hpK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hpK)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hHigh := sum_le_sum (s := J ∩ H) (fun z hz => hOtherGrade z (mem_inter.mp hz).2
    (fun he => hpJ (he ▸ (mem_inter.mp hz).1)))
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  have hPart := sum_sdiff (f := fun z => bareDegree G z) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ J ∩ H, bareDegree G z) = _ at hPart
  have hJ7 : (J ∩ H).card = 7 := by omega
  have hLost : ((B ∩ H) \ J).card = 0 := by omega
  have hKeep : B ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  exact ⟨J, hJ, hJLocal, hJ11, hJ7, hKeep, hJRet, hJAll⟩

#print axioms rank_twelve_no_eight_no_p_a_edges_p_local_eleven
end Erdos151.Order67
