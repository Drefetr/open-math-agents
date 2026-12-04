import Order67AtMostTwoMarkTenSevenRanks
import Order67PairedDTerminal
import Order67PairedLeafEndpoints
import Order67PairedLowGood

/-! The graph-level exclusion of two paired eight-spoke highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The two paired marks are impossible under the order-67 grade, spoke,
and local packing hypotheses. The centered terminals are constructed by
ordinary enlargement in the ambient graph. -/
theorem paired_eight_spoke_highs_impossible
    {n : Nat} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)} {a b : Fin n}
    (hH : H.card = 14) (ha : a ∈ H) (hb : b ∈ H) (hPair : Bare G a b)
    (hMarkGrade : ∀ z ∈ ({a, b} : Finset (Fin n)), bareDegree G z = 9)
    (hMarkSpokes : ∀ z ∈ ({a, b} : Finset (Fin n)), bareContacts G (univ \ H) z = 8)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hNonmark : ∀ z ∈ H \ {a, b}, bareContacts G (univ \ H) z ≤ 7)
    (hTen : ∃ z ∈ H \ {a, b}, bareDegree G z = 10)
    (hIndMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLocalFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      ∀ j : Nat, K.card = 9 + j →
      pairedLeafFloor j ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) : False := by
  classical
  let M : Finset (Fin n) := {a, b}
  let N (x : Fin n) := univ.filter (Bare G x)
  have hMSub : M ⊆ H := by
    intro z hz
    simp only [M, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have hMCard : M.card = 2 := by simp [M, hPair.1.ne]
  have hBareReverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨z, hx, hy⟩ => h.2 ⟨z, hy, hx⟩⟩
  have hNOld (x z : Fin n) (hz : z ∈ N x) : Bare G x z := (mem_filter.mp hz).2
  have hNSize (x : Fin n) : (N x).card = bareDegree G x := rfl
  have hNLow (x : Fin n) : (N x \ H).card = bareContacts G (univ \ H) x := by
    apply congrArg Finset.card
    ext z
    simp only [N, mem_sdiff, mem_filter, mem_univ, true_and]
    tauto
  have hNHigh (x : Fin n) : (N x ∩ H).card = bareContacts G H x := by
    apply congrArg Finset.card
    ext z
    simp only [N, mem_inter, mem_filter, mem_univ, true_and, and_comm]
  have hNInd (x : Fin n) : G.IsIndepSet (N x) := by
    intro u hu v hv _ huv
    exact (hNOld x u hu).2 ⟨v, (hNOld x v hv).1.symm, huv.symm⟩
  have hMarkHighEq (x : Fin n) (hx : x ∈ M) : (N x ∩ H).card = 1 := by
    have hParts := card_inter_add_card_sdiff (N x) H
    rw [hNSize x, hNLow x, hMarkGrade x hx, hMarkSpokes x hx] at hParts
    omega
  have hMarkHigh (x : Fin n) (hx : x ∈ M) : bareContacts G H x ≤ 1 := by
    rw [← hNHigh, hMarkHighEq x hx]
  have hMate (x y : Fin n) (hx : x ∈ M) (hy : y ∈ H) (hxy : Bare G x y) :
      N x ∩ H = {y} := by
    have hSub : ({y} : Finset (Fin n)) ⊆ N x ∩ H := singleton_subset_iff.mpr
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, hy⟩)
    exact (eq_of_subset_of_card_le hSub (by simp [hMarkHighEq x hx])).symm
  have haM : a ∈ M := by simp [M]
  have hbM : b ∈ M := by simp [M]
  have hMateA := hMate a b haM hb hPair
  have hMateB := hMate b a hbM ha (hBareReverse hPair)
  have hNoMarkContact : ∀ z ∈ H \ M, ¬ Bare G z a ∧ ¬ Bare G z b := by
    intro z hz
    obtain ⟨hzH, hzNot⟩ := mem_sdiff.mp hz
    constructor
    · intro hza
      have hMem : z ∈ N a ∩ H := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hBareReverse hza⟩, hzH⟩
      rw [hMateA] at hMem
      exact hzNot ((mem_singleton.mp hMem) ▸ hbM)
    · intro hzb
      have hMem : z ∈ N b ∩ H := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hBareReverse hzb⟩, hzH⟩
      rw [hMateB] at hMem
      exact hzNot ((mem_singleton.mp hMem) ▸ haM)
  have hSelected (K : Finset (Fin n)) (hK : G.IsIndepSet K) :
      ((K ∩ H) ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hxK := (mem_inter.mp (mem_inter.mp hx).1).1
    have hyK := (mem_inter.mp (mem_inter.mp hy).1).1
    have hxM := (mem_inter.mp hx).2
    have hyM := (mem_inter.mp hy).2
    simp only [M, mem_insert, mem_singleton] at hxM hyM
    rcases hxM with rfl | rfl <;> rcases hyM with rfl | rfl
    · rfl
    · exact (hK hxK hyK hPair.1.ne hPair.1).elim
    · exact (hK hyK hxK hPair.1.ne hPair.1).elim
    · rfl
  have hTenFloors (K : Finset (Fin n)) (hInd : G.IsIndepSet K) (hK : OrdinaryLocal G K) :
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hLocalFloor K hInd hK 1 h
    · intro h
      exact hLocalFloor K hInd hK 2 h
    · intro h
      exact hLocalFloor K hInd hK 3 h
  have hNoTenSeven : ∀ z ∈ H \ M, bareDegree G z = 10 →
      bareContacts G (univ \ H) z ≤ 6 := by
    intro z hz hzTen
    have hSeven := hNonmark z hz
    by_contra hNot
    have hzSpokes : bareContacts G (univ \ H) z = 7 := by omega
    obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd z)
    have hRank := at_most_two_mark_ten_seven_terminal_ranks (M := M)
      hH hMCard.le hMSub (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
      ((hNSize z).trans hzTen) ((hNLow z).trans hzSpokes) (hNOld z)
      hChain hK (hIndMax K hK) hLow hHigh (fun x hx => (hMarkGrade x hx).le)
      hMarkHigh hSpokes hNonmark (hTenFloors K hK hLocal)
    obtain ⟨_, _, _, _, hChosen, _, _⟩ := hRank
    have hBound := hSelected K hK
    omega
  have hLowGood : ∀ z ∈ H \ M,
      ((bareDegree G z = 10 ∧ bareContacts G (univ \ H) z = 6) ∨
       (bareDegree G z = 9 ∧ bareContacts G (univ \ H) z = 7)) →
      ∀ l ∉ H, G.Adj z l → Bare G z l := by
    intro z hz hType
    have hOld : ∀ y, y ∈ N z ↔ Bare G z y := by simp [N]
    have hParts := card_inter_add_card_sdiff (N z) H
    rw [hNSize, hNLow] at hParts
    rcases hType with ⟨hGrade, hSpoke⟩ | ⟨hGrade, hSpoke⟩
    · have hWidth : (N z ∩ H).card ≤ 4 := by omega
      apply paired_d_low_good (mem_sdiff.mp hz).1 ((hNSize z).trans hGrade)
        hWidth hOld hHigh hLow hIndMax
      intro K hInd hLocal hSize
      rcases hSize with hXI | hXII
      · simpa [hXI, pairedLeafFloor] using hLocalFloor K hInd hLocal 2 hXI
      · simpa [hXII, pairedLeafFloor] using hLocalFloor K hInd hLocal 3 hXII
    · have hWidth : (N z ∩ H).card = 2 := by omega
      exact paired_r_low_good hH hMCard hMSub hz ((hNSize z).trans hGrade)
        hWidth hOld hHigh hLow hMarkGrade hMarkHigh hSpokes hNonmark hNoTenSeven
        hIndMax hSelected hTenFloors
  have hNoSixSpokeCore : (∀ z ∈ H \ M, bareContacts G (univ \ H) z ≤ 6) →
      ∀ z ∈ H \ M, bareDegree G z = 10 → bareContacts G (univ \ H) z = 6 → False := by
    intro hAll z hz hzTen hzSpokes
    obtain ⟨K, m, hK, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd z)
    exact paired_d_terminal_impossible hH hMCard hMSub (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
      ((hNSize z).trans hzTen) ((hNLow z).trans hzSpokes) (hNOld z)
      hChain hK (hIndMax K hK) hLow hHigh hMarkHigh hSpokes hAll
      (hSelected K hK) (hTenFloors K hK hLocal)
  obtain ⟨K, m, hK, hKLocal, hKChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd a)
  obtain ⟨L, k, hL, hLLocal, hLChain⟩ := exists_ordinary_local_after_adjacency_enlargements (hNInd b)
  have hNineA := (hNSize a).trans (hMarkGrade a haM)
  have hNineB := (hNSize b).trans (hMarkGrade b hbM)
  have hSizeK := (enlargement_chain_bounds hKChain.toEnlargementChain).1
  have hSizeL := (enlargement_chain_bounds hLChain.toEnlargementChain).1
  rw [hNineA] at hSizeK
  rw [hNineB] at hSizeL
  exact paired_leaf_endpoints_forbidden hH ha hb hPair hNineA hNineB hMateA hMateB
    (hNOld a) (hNOld b) hKChain hLChain hK hL (hIndMax K hK) (hIndMax L hL)
    hLow hHigh (hMarkGrade a haM) (hMarkGrade b hbM) hSpokes hNonmark
    hNoTenSeven hNoMarkContact hTen hNoSixSpokeCore hLowGood
    (hLocalFloor K hK hKLocal m hSizeK) (hLocalFloor L hL hLLocal k hSizeL)

end Erdos151.Order67
