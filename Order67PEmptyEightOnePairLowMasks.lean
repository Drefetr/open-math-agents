import Order67PEmptyEightOnePairAttachment

/-! A discarded low's possible contacts with the eight required high witnesses. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset

/-- The indices are the other double center, the two single centers, the
inactive center, the other double's leaves, and the singles' leaves. -/
def eightOnePairLowMask (s : Finset (Fin 8)) : Prop :=
  (s ∩ {3,4,5,6,7}).card ≤ 2 ∧
  (s ∩ {0,3,6,7}).card ≤ 1 ∧
  (s ∩ {1,4,5}).card ≤ 1 ∧
  (s ∩ {2,4,5}).card ≤ 1 ∧
  (s ∩ {0,4}).card ≤ 1 ∧
  (s ∩ {0,5}).card ≤ 1 ∧
  (s ∩ {1,3}).card ≤ 1 ∧
  (s ∩ {2,3}).card ≤ 1 ∧
  (s ∩ {1,6}).card ≤ 1 ∧
  (s ∩ {2,7}).card ≤ 1

instance (s : Finset (Fin 8)) : Decidable (eightOnePairLowMask s) := by
  unfold eightOnePairLowMask
  infer_instance

private theorem eight_one_pair_masks_small :
    ∀ s ∈ (univ : Finset (Fin 8)).powerset,
      eightOnePairLowMask s → s.card ≤ 2 ∨ s = {0,1,2} := by
  decide +kernel

theorem eight_one_pair_low_masks_do_not_cover
    {a b c : Finset (Fin 8)}
    (ha : eightOnePairLowMask a) (hb : eightOnePairLowMask b) (hc : eightOnePairLowMask c) :
    a ∪ b ∪ c ≠ univ := by
  have hCases (s : Finset (Fin 8)) (hs : eightOnePairLowMask s) :
      s.card ≤ 2 ∨ s = {0,1,2} :=
    eight_one_pair_masks_small s (mem_powerset.mpr (subset_univ _)) hs
  let t : Finset (Fin 8) := {0,1,2}
  have hTriple : t.card = 3 := by decide
  have hFull : (univ : Finset (Fin 8)).card = 8 := by decide
  intro hEq
  have hh := card_union_le (a ∪ b) c
  have hh' := card_union_le a b
  rw [hEq,hFull] at hh
  have hOutside5 : ((univ : Finset (Fin 8)) \ t).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _),hFull,hTriple]
  have hSplit : (a ∪ b ∪ c) \ t = (a \ t) ∪ (b \ t) ∪ (c \ t) := by
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨(h | h) | h,hn⟩
      · exact Or.inl (Or.inl ⟨h,hn⟩)
      · exact Or.inl (Or.inr ⟨h,hn⟩)
      · exact Or.inr ⟨h,hn⟩
    · rintro ((⟨h,hn⟩ | ⟨h,hn⟩) | ⟨h,hn⟩)
      · exact ⟨Or.inl (Or.inl h),hn⟩
      · exact ⟨Or.inl (Or.inr h),hn⟩
      · exact ⟨Or.inr h,hn⟩
  have hCut := card_union_le ((a \ t) ∪ (b \ t)) (c \ t)
  rw [←hSplit,hEq,hOutside5] at hCut
  have hCut' := card_union_le (a \ t) (b \ t)
  have hCases' (s : Finset (Fin 8)) (hs : eightOnePairLowMask s) :
      (s.card ≤ 2 ∧ (s \ t).card ≤ 2) ∨ (s \ t).card = 0 := by
    rcases hCases s hs with h | h
    · exact Or.inl ⟨h,(card_le_card sdiff_subset).trans h⟩
    · exact Or.inr (by simp [show s = t from h])
  rcases hCases' a ha with ⟨_,_⟩ | _ <;>
    rcases hCases' b hb with ⟨_,_⟩ | _ <;>
    rcases hCases' c hc with ⟨_,_⟩ | _ <;> omega

#print axioms eight_one_pair_low_masks_do_not_cover
end Erdos151.Order67.ThirteenHighThirteen
