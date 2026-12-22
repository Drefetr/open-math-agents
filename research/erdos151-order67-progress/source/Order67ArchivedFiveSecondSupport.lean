import Order67DiscardedLowPairs

/-! Actual-low obstruction for a saturated row and an alternative support. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem archivedFiveBareSymm {u v : Fin n} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

open Classical in
/-- A receiving independent row cannot contain the old source and all four
new highs from its saturated two-swap terminal while having zero omitted-low
excess. The first discarded low sees the source and its two replacement
highs by bare edges. Low-goodness is required only for the four entrants. -/
theorem archived_five_saturated_entrants_in_zero_excess_row_impossible
    {I K H R : Finset (Fin n)} {center : Fin n}
    (hChain : OrdinaryEnlargementChain G I K 2)
    (hGain : (K ∩ H).card = (I ∩ H).card + 4)
    (hOld : ∀ a ∈ I, Bare G center a)
    (hCenterNotNew : center ∉ K \ I)
    (hNewSelected : K \ I ⊆ R) (hCenterSelected : center ∈ R)
    (hGood : ∀ z ∈ K \ I, ∀ a ∉ H, G.Adj z a → Bare G z a)
    (hIndependent : G.IsIndepSet R)
    (hZero : (∑ a ∈ (univ \ H) \ R, (bareContacts G R a - 2)) = 0) : False := by
  obtain ⟨a, b, haLow, _, _, hDiscarded, P, Q, hPCard, _, _, hEntrants, hPA, _⟩ :=
    ordinary_saturated_two_swap_pairs hChain hGain
  have haGone : a ∈ I \ K := by rw [hDiscarded]; simp
  have haI : a ∈ I := (mem_sdiff.mp haGone).1
  have haBare : Bare G center a := hOld a haI
  have hPNew : P ⊆ K \ I := by
    intro z hz
    rw [← hEntrants]
    exact mem_union_left _ hz
  have hPSelected : P ⊆ R := hPNew.trans hNewSelected
  have hCenterOut : center ∉ P := fun hc => hCenterNotNew (hPNew hc)
  have haNotR : a ∉ R := by
    intro haR
    exact hIndependent hCenterSelected haR haBare.1.ne haBare.1
  have hCountSub : insert center P ⊆ R.filter (Bare G a) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzP
    · exact mem_filter.mpr ⟨hCenterSelected, archivedFiveBareSymm haBare⟩
    · have hzBare : Bare G z a := hGood z (hPNew hzP) a haLow (hPA z hzP)
      exact mem_filter.mpr ⟨hPSelected hzP, archivedFiveBareSymm hzBare⟩
  have hCount := card_le_card hCountSub
  rw [card_insert_of_notMem hCenterOut, hPCard] at hCount
  change 2 + 1 ≤ bareContacts G R a at hCount
  have haOmitted : a ∈ (univ \ H) \ R :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ a, haLow⟩, haNotR⟩
  have hTerm : bareContacts G R a - 2 ≤
      ∑ z ∈ (univ \ H) \ R, (bareContacts G R z - 2) :=
    single_le_sum (f := fun z => bareContacts G R z - 2)
      (fun _ _ => Nat.zero_le _) haOmitted
  rw [hZero] at hTerm
  omega

end Erdos151.Order67
