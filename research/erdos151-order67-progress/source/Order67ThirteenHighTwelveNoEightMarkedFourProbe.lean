import Order67ThirteenHighTwelveNoEightMarkedFourNoEleven
import Order67ThirteenHighTwelveNoEightMarkedFourRetainedTen

/-! The seven-spoke anchor cannot have either required enlargement. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_marked_four_probe_contradiction
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (haT : a ∈ T) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hTypes : ∀ z ∈ T, z ≠ a → spokes G H z ≤ 5)
    (hRows : ∀ p ∈ T, spokes G H p = 5 → 1 ≤ bareContacts G (H \ T) p)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hGrade : ∀ z ∈ H \ T, bareDegree G z ≤ 9) : False := by
  let B := bareRow G a
  have haH := hTH haT
  have hB : G.IsIndepSet B := bare_row_independent a
  have hB9 : B.card = 9 := (bare_row_card a).trans ha9
  have haB : a ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) a).1
    change (B ∩ H).card + spokes G H a = bareDegree G a at hc
    omega
  have hExt : B ∩ H ⊆ H \ T := by
    intro z hz
    have hzB := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have haz := (mem_filter.mp hzB).2
    have hzT : z ∉ T := by
      intro hzT
      exact (hTind haT hzT haz.1.ne) haz.1
    exact mem_sdiff.mpr ⟨ hzH, hzT ⟩
  have hOld : ∀ z ∈ B ∩ H, bareDegree G z ≠ 10 := by
    intro z hz
    have hg := hGrade z (hExt hz)
    omega
  have hRet : bareContacts G (B \ H) a = 7 := by
    have he : bareContacts G (B \ H) a = spokes G H a := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext z
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B a = 9 := by
    change (B.filter (Bare G a)).card = 9
    have he : B.filter (Bare G a) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB9]
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 9)
      (fun z hz => hGrade z (hExt hz))
    have hCards := card_sdiff_add_card_inter B H
    have hEx := single_le_sum (s := univ \ B) (f := fun z => bareContacts G B z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, haB ⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
    omega
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hDrop := low_contacts_drop_at_most_one (H := H) a hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) a hStep
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 6 ≤ bareContacts G (I \ H) a := by omega
  have hIAll : 8 ≤ bareContacts G I a := by omega
  have haI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) a)
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨ J, hJ, hStep2 ⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep2.size, hI10]
    have hDrop2 := low_contacts_drop_at_most_one (H := H) a hStep2
    have hJRet : 5 ≤ bareContacts G (J \ H) a := by omega
    have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
    have hChain2 : EnlargementChain B J 2 := .step hStep.size hStep.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have hJLocal := retained_contacts_local_of_successor_cap haH hJ (k := 2) (by omega)
      (fun K hK hKsize haK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) haK)
    exact rank_twelve_marked_four_no_retained_local_eleven c hH hAlpha hSpokes
      hTH hT4 haT haJ hTypes hRows hCross hGrade hJ hJLocal hJ11 (by omega) hJRet
  exact rank_twelve_no_eight_retained_two_non_tens_no_local_ten c hH hAlpha hSpokes
    hI hLocal hI10 haI hIAll hWidth hOld (by omega)

#print axioms rank_twelve_marked_four_probe_contradiction
end Erdos151.Order67
