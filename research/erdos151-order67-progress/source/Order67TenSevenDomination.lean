import Order67GraphTerminalOverlap

/-! The independent-append test at a bare ten with seven low spokes. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem bare_degree_sum_le_card_and_high_card {S H : Finset (Fin n)}
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) :
    (∑ v ∈ S, bareDegree G v) ≤ 5 * S.card + 5 * (S ∩ H).card := by
  have hHighSum : (∑ v ∈ S ∩ H, bareDegree G v) ≤ 10 * (S ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hHigh v (mem_inter.mp hv).2) :
      (∑ v ∈ S ∩ H, bareDegree G v) ≤ ∑ _ ∈ S ∩ H, 10)
  have hLowSum : (∑ v ∈ S \ H, bareDegree G v) ≤ 5 * (S \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
      (∑ v ∈ S \ H, bareDegree G v) ≤ ∑ _ ∈ S \ H, 5)
  have hSplit := sum_sdiff (f := bareDegree G) (show S ∩ H ⊆ S from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_inter_add_card_sdiff S H
  omega

private theorem bare_ten_no_independent_append_of_width {I H : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ H) (hy : y ∉ I) (hOldCard : I.card = 10)
    (hAHigh : (insert y I ∩ H).card ≤ 4)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ v ∈ univ \ S, min (bareContacts G S v) 2) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  classical
  intro hAppend
  have hNoTerminal (S : Finset (Fin n)) (hInd : G.IsIndepSet S) (hLocal : OrdinaryLocal G S)
      (hProfile : (S.card = 11 ∧ (S ∩ H).card ≤ 4 ∧ 10 ≤ bareContacts G S x) ∨
        (S.card = 12 ∧ (S ∩ H).card ≤ 6 ∧ 9 ≤ bareContacts G S x)) : False := by
    have hSize : S.card = 11 ∨ S.card = 12 := hProfile.imp And.left And.left
    have hCenter : 0 < bareContacts G S x := by
      rcases hProfile with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    have hxOut : x ∉ S := by
      intro hxIn
      obtain ⟨v, hv⟩ := card_pos.mp hCenter
      obtain ⟨hvS, hvBare⟩ := mem_filter.mp hv
      exact hInd hxIn hvS hvBare.1.ne hvBare.1
    have hFloor' := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut (hFloor S hInd hLocal hSize)
    have hRaw := bare_degree_sum_le_card_and_high_card (S := S) hHigh hLow
    rcases hProfile with ⟨hSize, hWidth, hCenter⟩ | ⟨hSize, hWidth, hCenter⟩ <;> omega
  have hContacts (S : Finset (Fin n)) : (I ∩ S).card ≤ bareContacts G S x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvI, hvS⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hvS, hOld v hvI⟩
  let A := insert y I
  change (A ∩ H).card ≤ 4 at hAHigh
  have hA : A.card = 11 := by rw [show A = insert y I from rfl, card_insert_of_notMem hy, hOldCard]
  have hIA : I ⊆ A := subset_insert _ _
  by_cases hLocal : OrdinaryLocal G A
  · have hCenter := hContacts A
    rw [inter_eq_left.mpr hIA, hOldCard] at hCenter
    exact hNoTerminal A hAppend hLocal (Or.inl ⟨hA, hAHigh, hCenter⟩)
  · obtain ⟨B, hBInd, hBStep⟩ := exists_ordinary_enlargement_step hAppend hLocal
    have hB : B.card = 12 := by rw [hBStep.size, hA]
    have hBLocal : OrdinaryLocal G B := by
      by_contra hNotLocal
      obtain ⟨C, hCInd, hCStep⟩ := exists_ordinary_enlargement_step hBInd hNotLocal
      have hMaxC := hMax C hCInd
      have hCSize := hCStep.size
      omega
    have hChain : EnlargementChain A B 1 := .step hBStep.size hBStep.lost (.refl B)
    have hBWidth := enlargement_chain_high_count (H := H) hChain
    have hLost : (I \ B).card ≤ 1 := by
      exact (card_le_card (sdiff_subset_sdiff_left B hIA)).trans hBStep.lost
    have hRetained := card_sdiff_add_card_inter I B
    have hCenter := hContacts B
    exact hNoTerminal B hBInd hBLocal (Or.inr ⟨hB, by omega, by omega⟩)

/-- A bare ten with at most three old highs has no independent append when
independence is at most twelve and the ordinary-local floors hold. A local
eleven would have raw cap 75 versus a centered floor of 82. If an eleven
enlarges, the resulting twelve is local and has raw cap 90 versus 91. -/
theorem bare_ten_three_highs_no_independent_append {I H : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ H) (hy : y ∉ I) (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card ≤ 3)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ v ∈ univ \ S, min (bareContacts G S v) 2) :
    ¬ G.IsIndepSet (insert y I : Finset (Fin n)) := by
  have hSub : insert y I ∩ H ⊆ insert y (I ∩ H) := by
    intro v hv
    obtain ⟨hvA, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvA with rfl | hvI
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hvI, hvH⟩)
  have hCount := (card_le_card hSub).trans (card_insert_le y (I ∩ H))
  exact bare_ten_no_independent_append_of_width hx hy hOldCard (by omega) hOld hHigh hLow hMax hFloor

/-- A bare ten with at most four high neighbors has only bare edges to
lows. An appended low does not increase its initial high width. -/
theorem bare_ten_four_highs_low_good {I H : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ H) (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card ≤ 4)
    (hOld : ∀ v, v ∈ I ↔ Bare G x v)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 11 ∨ S.card = 12) →
      10 * S.card - 36 ≤ ∑ v ∈ univ \ S, min (bareContacts G S v) 2) :
    ∀ y ∉ H, G.Adj x y → Bare G x y := by
  intro y hyH hy
  by_contra hNotBare
  have hyI : y ∉ I := fun hyI => hNotBare ((hOld y).mp hyI)
  have hSub : insert y I ∩ H ⊆ I ∩ H := by
    intro z hz
    obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzA with rfl | hzI
    · exact (hyH hzH).elim
    · exact mem_inter.mpr ⟨hzI, hzH⟩
  apply bare_ten_no_independent_append_of_width hx hyI hOldCard
    ((card_le_card hSub).trans hOldHigh) (fun v hv => (hOld v).mp hv) hHigh hLow hMax hFloor
  intro a ha b hb hne hab
  change a ∈ insert y I at ha
  change b ∈ insert y I at hb
  rcases mem_insert.mp ha with hEq | haOld
  · subst a
    rcases mem_insert.mp hb with hEq | hbOld
    · exact hne hEq.symm
    · exact ((hOld b).mp hbOld).2 ⟨y, hy.symm, hab⟩
  · rcases mem_insert.mp hb with hEq | hbOld
    · subst b
      exact ((hOld a).mp haOld).2 ⟨y, hy.symm, hab.symm⟩
    · exact ((hOld a).mp haOld).2 ⟨b, ((hOld b).mp hbOld).1.symm, hab.symm⟩

end Erdos151.Order67
