import Order67LeafDomination

/-! Domination from two large spoke deficits in a bare ten. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- In the zero-mark case, a bare ten dominates if it contains at least four
lows and at least two highs with at most four low spokes. Any attempted
append keeps too much of this deficit at XI or XII. The center is pure. -/
theorem zero_mark_two_large_deficits_dominate
    {I H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hI : I.card = 10)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hOldLows : 4 ≤ (I \ H).card)
    (hOldDeficits : 2 ≤ ((I ∩ H).filter fun v => bareContacts G (univ \ H) v ≤ 4).card)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) :
    (∀ y ∉ I, ∃ a ∈ I, G.Adj y a) ∧
      (∀ y, G.Adj x y → Bare G x y) := by
  let c := fun v => bareContacts G (univ \ H) v
  let poor := (I ∩ H).filter fun v => c v ≤ 4
  have hDom (y : Fin n) (hyI : y ∉ I) : ∃ a ∈ I, G.Adj y a := by
    by_contra! hMiss
    have hIInd : G.IsIndepSet I := by
      intro a ha b hb _ hab
      exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
    have hAppend := indep_insert_of_misses hIInd hMiss
    obtain ⟨K, m, hInd, hLocal, hChain⟩ :=
      exists_ordinary_local_after_adjacency_enlargements hAppend
    obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
    rw [card_insert_of_notMem hyI, hI] at hSize
    have hMaxK := hMax K hInd
    have hm : m ≤ 1 := by omega
    have hLostOld {T : Finset (Fin n)} (hT : T ⊆ I) : (T \ K).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left K (hT.trans (subset_insert y I)))).trans hLost
    have hOldSplit := card_sdiff_add_card_inter I K
    have hOldLost := hLostOld (Subset.refl I)
    have hOldKeep : (I ∩ K).card ≤ bareContacts G K x :=
      card_le_card fun a ha =>
        mem_filter.mpr ⟨(mem_inter.mp ha).2, hOld a (mem_inter.mp ha).1⟩
    have hxOut : x ∉ K := by
      intro hxK
      have hPositive : 0 < bareContacts G K x := by omega
      obtain ⟨a, ha⟩ := card_pos.mp hPositive
      obtain ⟨haK, hxa⟩ := mem_filter.mp ha
      exact hInd hxK haK hxa.1.ne hxa.1
    have hLowSplit := card_sdiff_add_card_inter (I \ H) K
    have hLostLow := hLostOld (show I \ H ⊆ I from sdiff_subset)
    have hKeptLow : ((I \ H) ∩ K).card ≤ bareContacts G (K \ H) x := by
      apply card_le_card
      intro a ha
      obtain ⟨haOld, haK⟩ := mem_inter.mp ha
      obtain ⟨haI, haH⟩ := mem_sdiff.mp haOld
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haK, haH⟩, hOld a haI⟩
    let S := K ∩ H
    let retained := S ∩ poor
    have hRetained : retained = poor ∩ K := by
      ext v
      simp only [retained, S, poor, mem_filter, mem_inter]
      tauto
    have hPoor : 2 ≤ poor.card := hOldDeficits
    have hPoorI : poor ⊆ I := (filter_subset _ _).trans inter_subset_left
    have hPoorLost := hLostOld hPoorI
    have hPoorSplit := card_sdiff_add_card_inter poor K
    rw [← hRetained] at hPoorSplit
    have hDeficits : S.card + 3 * retained.card ≤ ∑ v ∈ S, (8 - c v) := by
      calc
        _ = ∑ v ∈ S, (1 + if v ∈ poor then 3 else 0) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.mul_one]
          rw [← sum_filter, filter_mem_eq_inter]
          simp [retained, Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro v hv
          have hvH := (mem_inter.mp hv).2
          by_cases hvPoor : v ∈ poor
          · have hvC : c v ≤ 4 := (mem_filter.mp hvPoor).2
            simp [hvPoor]
            omega
          · have hvC : c v ≤ 7 := hSpokes v hvH
            simp [hvPoor]
            omega
    have hSpokes8 (v : Fin n) (hv : v ∈ H) : c v ≤ 8 :=
      (hSpokes v hv).trans (by decide)
    let F := if m = 0 then 74 else 84
    obtain ⟨hXI, hXII⟩ := hFloor K hLocal
    have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
      · simpa [F, h] using hXI (by omega)
      · simpa [F, h] using hXII (by omega)
    have hMark := bare_selected_spoke_deficit_and_center_low_bound hInd hH hx hxOut hLow hSpokes8 hF
    change F + bareContacts G (K \ H) x + (∑ v ∈ S, (8 - c v)) ≤
      5 * K.card + 28 + S.card at hMark
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h <;>
      simp [F, h] at hMark <;> omega
  refine ⟨hDom, ?_⟩
  intro y hyAdj
  by_contra hyBare
  have hyI : y ∉ I := fun hy => hyBare (hOld y hy)
  obtain ⟨a, ha, hya⟩ := hDom y hyI
  exact (hOld a ha).2 ⟨y, hyAdj.symm, hya⟩

end Erdos151.Order67
