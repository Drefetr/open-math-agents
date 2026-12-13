import Order67ThirteenHighTwelveSplitCyclePrivateTable

/-! Two realized parity supports with the same six-cycle side exceed the physical private-low capacity. -/
namespace Erdos151.Order67.AfterIsolation
open Finset

def indexedSplitClass (a : Fin 4) : Finset (Fin 10) :=
  splitCycleClass (decide (2 ≤ a.val)) (decide (a.val % 2 = 1))

theorem split_class_list_has_index {T : Finset (Fin 10)} (hT : T ∈ splitClassList) :
    ∃ a : Fin 4, indexedSplitClass a = T := by
  simp only [splitClassList,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem indexed_split_differences_joined :
    ∀ a b : Fin 4, a.val % 2 = b.val % 2 → ∀ i j : Fin 10,
      i ∈ indexedSplitClass a \ indexedSplitClass b →
      j ∈ indexedSplitClass b \ indexedSplitClass a → splitCycleAdjacent i j := by decide +kernel

def splitFamilyPrivate (E : Finset (Fin 10)) (F : Finset (Fin 4)) (i : Fin 10) : Nat :=
  if i ∈ E then 0 else
    if ∃ a : Fin 4, a ∈ F ∧ i ∉ indexedSplitClass a ∧ Disjoint (indexedSplitClass a) E then 3 else 4

def splitFamilyLoss (E : Finset (Fin 10)) (a : Fin 4) : Nat := 1 - (indexedSplitClass a ∩ E).card

def splitFamilyMass (E : Finset (Fin 10)) (F : Finset (Fin 4)) (a b : Fin 4) : Nat :=
  let V := indexedSplitClass a ∪ indexedSplitClass b
  27 + (∑ i ∈ V, ((if i ∈ E then 6 else 7) + splitFamilyPrivate E F i)) +
    2*(∑ i ∈ univ \ V, splitFamilyPrivate E F i)

def splitFamilyCheck (E : Finset (Fin 10)) (F : Finset (Fin 4)) : Bool :=
  if E.card = 0 ∨ 2 < E.card then true else
  if (∀ a ∈ F, (indexedSplitClass a ∩ E).card ≤ 1) ∧
      (∀ i : Fin 10, i ∉ E → ∃ a : Fin 4, a ∈ F ∧ i ∉ indexedSplitClass a) then
    decide (∃ a b : Fin 4, a ∈ F ∧ b ∈ F ∧ a.val % 2 = b.val % 2 ∧
      108 + splitFamilyLoss E a + splitFamilyLoss E b < splitFamilyMass E F a b)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem split_family_all :
    (atlasListSubsets (List.finRange 10)).all (fun E =>
      (atlasListSubsets (List.finRange 4)).all (splitFamilyCheck E)) = true := by decide +kernel

theorem split_cycle_family_overpayment (E : Finset (Fin 10)) (F : Finset (Fin 4))
    (hPos : 0 < E.card) (hTwo : E.card ≤ 2) (hCount : ∀ a ∈ F, (indexedSplitClass a ∩ E).card ≤ 1)
    (hRows : ∀ i : Fin 10, i ∉ E → ∃ a : Fin 4, a ∈ F ∧ i ∉ indexedSplitClass a) :
    ∃ a b : Fin 4, a ∈ F ∧ b ∈ F ∧ a.val % 2 = b.val % 2 ∧
      108 + splitFamilyLoss E a + splitFamilyLoss E b < splitFamilyMass E F a b := by
  have outer := List.all_eq_true.mp split_family_all E (atlasFinset_mem_listSubsets E)
  have inner := List.all_eq_true.mp outer F (atlasFinset_mem_listSubsets F)
  unfold splitFamilyCheck at inner
  rw [if_neg (show ¬ (E.card = 0 ∨ 2 < E.card) by omega),if_pos ⟨hCount,hRows⟩] at inner
  exact of_decide_eq_true inner

#print axioms split_class_list_has_index
#print axioms indexed_split_differences_joined
#print axioms split_cycle_family_overpayment
end Erdos151.Order67.AfterIsolation
