import Order67PairedTerminalCompatibility

/-! Fixed-label compatibility for the exceptional source-12 row in the first
zero-mark degree-five label. The rank budgets alone permit that row; the
following lemmas isolate the extra actual-low / source-9 compatibility. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A support meeting an actual low's bare mask in three selected highs is
impossible when the terminal has zero total omitted-low excess. -/
theorem zero_omitted_low_excess_excludes_three_mask_contacts
    {K H T : Finset (Fin n)} {l : Fin n}
    (hInd : G.IsIndepSet K)
    (hZero : (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) = 0)
    (hlow : l ∉ H)
    (hSupport : T ⊆ K ∩ H)
    (hMask : T ⊆ bareHighMask G H l)
    (hThree : 3 ≤ T.card) : False := by
  classical
  by_cases hlK : l ∈ K
  · have hDisjoint := chosen_high_disjoint_bareHighMask (G := G) (H := H) hInd hlK
    have hEmpty : T = ∅ := by
      have hNo : ∀ v, v ∉ T := by
        intro v hv
        have hvS : v ∈ K ∩ H := hSupport hv
        exact Finset.disjoint_left.mp hDisjoint hvS (hMask hv)
      ext v
      simp [hNo v]
    simp [hEmpty] at hThree
  · have hlOmitted : l ∈ (univ \ H) \ K :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ l, hlow⟩, hlK⟩
    have hTerm : bareContacts G K l - 2 = 0 := by
      have hOne := single_le_sum (f := fun z => bareContacts G K z - 2)
        (fun _ _ => Nat.zero_le _) hlOmitted
      rw [hZero] at hOne
      omega
    have hCount : T.card ≤ bareContacts G K l := by
      have hInter : T ⊆ (K ∩ H) ∩ bareHighMask G H l :=
        fun v hv => mem_inter.mpr ⟨hSupport hv, hMask hv⟩
      calc
        T.card ≤ ((K ∩ H) ∩ bareHighMask G H l).card := card_le_card hInter
        _ = bareContacts G (K ∩ H) l := by
          symm
          exact bareContacts_high_eq_mask_inter_card
            (S := K ∩ H) (H := H) inter_subset_right l
        _ ≤ bareContacts G K l := by
          change ((K ∩ H).filter (Bare G l)).card ≤ (K.filter (Bare G l)).card
          exact card_le_card (filter_subset_filter (Bare G l) inter_subset_left)
    omega

/-- The exceptional source-12 row asks one physical discarded low to hit
`{center,a,b}`. Any source-9 terminal whose selected high support contains
those three vertices and has zero omitted-low excess rules that row out.

Source-row completeness and zero-excess are explicit inputs: they are
supplied by the finite raw-row audit and the checked source-9 row budget. -/
theorem zero_mark_degree_five_exceptional_pair_conflict
    {I K12 K9 H good : Finset (Fin n)}
    {pair : Fin n → Finset (Fin n)} {l center a b : Fin n}
    (hPair : ActualLowMaskPairing G I K12 H good pair)
    (hInd9 : G.IsIndepSet K9)
    (hZero9 : (∑ z ∈ (univ \ H) \ K9, (bareContacts G K9 z - 2)) = 0)
    (hCenterH : center ∈ H)
    (hOld : ∀ z ∈ I, Bare G center z)
    (hl : l ∈ (I \ K12) \ H)
    (hPairA : a ∈ pair l) (hPairB : b ∈ pair l)
    (hGoodA : a ∈ good) (hGoodB : b ∈ good)
    (hA : a ∈ K9 ∩ H) (hB : b ∈ K9 ∩ H)
    (hCenter : center ∈ K9 ∩ H)
    (hDistinct : center ≠ a ∧ center ≠ b ∧ a ≠ b) : False := by
  have hKnown := hPair.known_source_mask_subset hCenterH hOld hl
  let T := ({center, a, b} : Finset (Fin n))
  have hSupport : T ⊆ K9 ∩ H := by
    intro v hv
    have hv' : v = center ∨ v = a ∨ v = b := by simpa [T] using hv
    rcases hv' with hv | hv | hv
    · subst v; exact hCenter
    · subst v; exact hA
    · subst v; exact hB
  have hMask : T ⊆ bareHighMask G H l := by
    intro v hv
    have hv' : v = center ∨ v = a ∨ v = b := by simpa [T] using hv
    rcases hv' with hv | hv | hv
    · subst v; exact hKnown (by simp)
    · subst v; exact hKnown (by simp [hPairA, hGoodA])
    · subst v; exact hKnown (by simp [hPairB, hGoodB])
  have hThree : 3 ≤ T.card := by
    simp [T, hDistinct]
  exact zero_omitted_low_excess_excludes_three_mask_contacts
    hInd9 hZero9 (mem_sdiff.mp hl).2 hSupport hMask hThree

end Erdos151.Order67
