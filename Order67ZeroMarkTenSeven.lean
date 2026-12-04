import Order67AtMostTwoMarkTenSevenRanks

/-! Exclusion of a seven-spoke grade ten in the graph with no marks. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- With fourteen highs and no eight-spoke high, a bare `(10,7)` center
would have an ordinary enlargement terminal that selects a mark. -/
theorem no_ten_seven_without_eight_spokes
    {n : Nat} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)} {x : Fin n}
    (hH : H.card = 14) (hx : x ∈ H)
    (hTen : bareDegree G x = 10) (hSeven : bareContacts G (univ \ H) x = 7)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoMarks : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 7)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack)) :
    False := by
  classical
  let I := univ.filter (Bare G x)
  have hOld (z : Fin n) (hz : z ∈ I) : Bare G x z := (mem_filter.mp hz).2
  have hInd : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact (hOld u hu).2 ⟨v, (hOld v hv).1.symm, huv.symm⟩
  have hSize : I.card = 10 := hTen
  have hSpokes : (I \ H).card = 7 := by
    rw [← hSeven]
    apply congrArg Finset.card
    ext z
    simp only [I, mem_filter, mem_sdiff, mem_univ, true_and, and_comm]
  obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hInd
  have hRanks := at_most_two_mark_ten_seven_terminal_ranks (M := ∅)
    hH (by simp) (by simp) hx (by simp) hSize hSpokes hOld
    hChain hK (hMax K hK) hLow hHigh (by simp) (by simp)
    (fun z hz => (hNoMarks z hz).trans (by decide))
    (fun z hz => hNoMarks z (mem_sdiff.mp hz).1) (hFloors K hLocal)
  have hMark := hRanks.2.2.2.1
  simp at hMark

end Erdos151.Order67
