import Order67NineAnchorEighteenEightCoverPhysical
import Order67TenAnchorTightLinks

/-! Close the 49-edge boundary from the exact contact ledger and the small cover checks. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def EightUntouchedCover (rows : Array Nat) (capacity : Fin 8 → Nat) (largeBudget : Nat) : Prop :=
  ∃ supports : List Nat,
    (∀ m ∈ supports, m ∈ eightCoverOptions rows) ∧
    (∀ p ∈ eightCoverPairs rows, ∃ m ∈ supports, eightCoverContains m p = true) ∧
    (∀ v : Fin 8, supports.countP (fun m => m.testBit v.val) ≤ capacity v) ∧
    supports.countP eightCoverLarge ≤ largeBudget

/-- The two cover exclusions needed on each of the three untouched atlas graphs. -/
def EighteenUntouchedEightCoversExcluded : Prop :=
  ∀ i : Fin 410, i.val ∈ residualAtlasGood8 →
    let rows := triangleFreeTwelveOutside i
    (∀ x : Fin 8, ¬ EightUntouchedCover rows (fun y => if y = x then 1 else 2) 8) ∧
      ¬ EightUntouchedCover rows (fun _ => 2) 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem eight_untouched_cover_atlas_index (i : Fin 410) :
    i.val ∈ residualAtlasGood8 → ∃ j : Fin 3, triangleFreeTwelveOutside i = eightCoverGraphs j := by
  revert i
  decide +kernel

theorem eight_untouched_covers_excluded : EighteenUntouchedEightCoversExcluded := by
  intro i hi
  dsimp only
  obtain ⟨j, hj⟩ := eight_untouched_cover_atlas_index i hi
  rw [hj]
  exact ⟨fun x => eight_cover_preused_impossible j x (fun y => if y = x then 1 else 2) 8 (by simp),
    eight_cover_two_large_impossible j⟩

open Classical in
private theorem three_private_link_empty_of_cover_check (hChecked : EighteenUntouchedEightCoversExcluded)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 18)
    (hCapacity : ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2)
    (hP : (privateGroup (G := G) I a).card = 3)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 10) :
    (tenAnchorLink (G := G) I a).card = 0 := by
  obtain ⟨i, hi, e, hAdj⟩ := nine_anchor_three_private_untouched_eight_label hG hNo14 hI hSize ha hOrder hP hCross
  let rows := triangleFreeTwelveOutside i
  let masks := eightUntouchedMaskList G e I a
  by_contra hNonempty
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
  have hvT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hv
  let x := e.symm ⟨v, hvT⟩
  have hx : (e x).val = v := by simp [x]
  have hAx : a ∈ ordinaryNeighbors (G := G) I (e x).val := by
    rw [hx]
    exact mem_ordinaryNeighbors.mpr ⟨ha, (mem_filter.mp hv).2.symm⟩
  have hUsage (y : Fin 8) : masks.countP (fun m => m.testBit y.val) ≤ if y = x then 1 else 2 := by
    rw [eight_untouched_mask_usage e a y]
    have hy := hCapacity (e y).val (mem_tenAnchorUntouched.mp (e y).property).1
    by_cases hEq : y = x
    · subst y
      rw [if_pos rfl, card_erase_of_mem hAx]
      omega
    · exact (card_le_card (erase_subset _ _)).trans (by simpa only [if_neg hEq] using hy)
  have hLength : masks.length = 8 := by
    simp [masks, eightUntouchedMaskList, length_sort, card_erase_of_mem ha, hSize]
  have hLarge : masks.countP eightCoverLarge ≤ 8 := List.countP_le_length.trans_eq hLength
  exact ((hChecked i hi).1 x)
    ⟨masks, eight_untouched_mask_options hG e rows hAdj a,
      eight_untouched_mask_pairs hNo14 hI hSize ha hP e rows hAdj, hUsage, hLarge⟩

open Classical in
theorem nine_anchor_eighteen_excluded_of_exact_ledger (hChecked : EighteenUntouchedEightCoversExcluded)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (residue (G := G) I).card = 18)
    (hCapacity : ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2)
    (hOne : (I.filter fun b => (privateGroup (G := G) I b).card = 1).card ≤ 2)
    (hSomeThree : ∃ a ∈ I, (privateGroup (G := G) I a).card = 3)
    (hRows : ∀ b ∈ I, (privateGroup (G := G) I b).card = 1 ∨
      ((privateGroup (G := G) I b).card = 3 ∧ crossContacts (G := G) I (residue (G := G) I) b = 10) ∨
      ((privateGroup (G := G) I b).card = 4 ∧ (tenAnchorLink (G := G) I b).card ≤ 2)) : False := by
  obtain ⟨a, ha, haThree⟩ := hSomeThree
  have hCross : crossContacts (G := G) I (residue (G := G) I) a = 10 := by
    rcases hRows a ha with h | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨i, hi, e, hAdj⟩ := nine_anchor_three_private_untouched_eight_label hG hNo14 hI hSize ha hOrder haThree hCross
  let rows := triangleFreeTwelveOutside i
  let masks := eightUntouchedMaskList G e I a
  have hTR : tenAnchorUntouched G I (privateGroup (G := G) I a) ⊆ residue (G := G) I :=
    fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hUsage (x : Fin 8) : masks.countP (fun m => m.testBit x.val) ≤ 2 := by
    rw [eight_untouched_mask_usage e a x]
    exact (card_le_card (erase_subset _ _)).trans (hCapacity (e x).val (hTR (e x).property))
  have hSmall (b : Fin 67) (hb : b ∈ I) (hLarge : 3 ≤ (tenAnchorLink (G := G) I b).card) :
      (privateGroup (G := G) I b).card = 1 := by
    rcases hRows b hb with h | ⟨hp, hc⟩ | ⟨_, hFour⟩
    · exact h
    · have hEmpty := three_private_link_empty_of_cover_check hChecked hG hNo14 hI hSize hb hOrder hCapacity hp hc
      omega
    · omega
  have hLarge := eight_untouched_mask_large_count hTR e a hSmall hOne
  exact (hChecked i hi).2
    ⟨masks, eight_untouched_mask_options hG e rows hAdj a,
      eight_untouched_mask_pairs hNo14 hI hSize ha haThree e rows hAdj, hUsage, hLarge⟩

end Erdos151.Order67
