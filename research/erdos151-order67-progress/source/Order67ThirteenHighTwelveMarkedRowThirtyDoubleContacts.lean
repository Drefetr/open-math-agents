import Order67ThirteenHighTwelveNearMarkedLowLocalFiberCapacity

/-! A marked bare row has at least thirty double-contact outside lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts oneContact fiber sum_fiber_sizes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}

theorem marked_row_thirty_double_low_contacts
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (huH : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    let W := lows H \ C
    (∀ l ∈ W, 1 ≤ ordinaryContacts G C l) ∧
      30 ≤ (W.filter fun l => 2 ≤ ordinaryContacts G C l).card ∧
      76 ≤ ∑ l ∈ W, ordinaryContacts G C l := by
  let C := (lows H).filter (Bare G u)
  let W := lows H \ C
  let One := oneContact G C W
  let Many := W.filter fun l => 2 ≤ ordinaryContacts G C l
  have hC8 : C.card = 8 := hu8
  have hCLow : ∀ l ∈ C, l ∉ H := fun l hl => (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCbare : C.filter (Bare G u) = C := filter_eq_self.mpr (fun l hl => (mem_filter.mp hl).2)
  have hSeven : 7 ≤ bareContacts G C u := by
    change 7 ≤ (C.filter (Bare G u)).card
    rw [hCbare,hC8]
    decide
  obtain ⟨hDom,hFiber⟩ := near_marked_low_eight_low_local_fiber_capacity ctx hH hAlpha h hGrade
    huH hu8 hC hC8 hCLow hSeven
  have hLcard : (lows H).card = 54 := by
    change ((univ : Finset (Fin 67)) \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hWcard : W.card = 46 := by
    change (lows H \ C).card = 46
    rw [card_sdiff_of_subset (filter_subset _ _),hLcard,hC8]
  have hPos (l : Fin 67) (hl : l ∈ W) : 1 ≤ ordinaryContacts G C l := by
    obtain ⟨a,ha,hla⟩ := hDom l hl
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hla⟩⟩
  have hOne : One.card ≤ 16 := by
    have hh := sum_le_sum hFiber
    have hs : (∑ _a ∈ C, (2 : Nat)) = 16 := by simp [hC8]
    rw [hs,sum_fiber_sizes] at hh
    exact hh
  have hOneSub : One ⊆ W := filter_subset _ _
  have hManyEq : Many = W \ One := by
    ext l
    simp only [Many,One,oneContact,mem_filter,mem_sdiff]
    constructor
    · intro hl
      exact ⟨hl.1,fun h1 => by have := h1.2; omega⟩
    · intro hl
      have hp := hPos l hl.1
      have hn : ordinaryContacts G C l ≠ 1 := fun he => hl.2 ⟨hl.1,he⟩
      exact ⟨hl.1,by omega⟩
  have hMany : 30 ≤ Many.card := by
    have hh := card_sdiff_add_card_inter W One
    rw [inter_eq_right.mpr hOneSub,← hManyEq] at hh
    omega
  have hPoint (l : Fin 67) (hl : l ∈ W) :
      1 + (if 2 ≤ ordinaryContacts G C l then 1 else 0) ≤ ordinaryContacts G C l := by
    have hp := hPos l hl
    split_ifs <;> omega
  have hSum := sum_le_sum hPoint
  have hSumLeft : (∑ l ∈ W, (1 + (if 2 ≤ ordinaryContacts G C l then 1 else 0))) =
      W.card + Many.card := by
    rw [sum_add_distrib,← sum_filter]
    simp [Many]
  rw [hSumLeft] at hSum
  refine ⟨hPos,hMany,?_⟩
  change 76 ≤ ∑ l ∈ W, ordinaryContacts G C l
  omega

#print axioms marked_row_thirty_double_low_contacts
end Erdos151.Order67.AfterIsolation
