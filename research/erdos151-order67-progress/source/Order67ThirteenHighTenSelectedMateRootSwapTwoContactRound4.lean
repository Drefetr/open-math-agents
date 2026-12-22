import Order67ThirteenHighTenSelectedMateDeltaFiveRootTwoHighMissRound4
/-! One outside low root-neighbour plus at most one added high gives two contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K A : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_root_private_swap_two_contact_cap_round4
    {v a x q : Fin 67} (hxq : x ≠ q)
    (hSelected : ∀ r ∈ H, G.Adj v r → r ∈ K)
    (hUniqueLow : ∃! r, r ∉ H ∧ r ∉ K ∧ Bare G v r)
    (hAout : ∀ r ∈ A, r ∉ K)
    (hNoBoth : ¬ (G.Adj v x ∧ G.Adj v q)) :
    bareContacts G (insert x (insert q (A.erase a))) v ≤ 2 := by
  let B := (A.erase a).filter (Bare G v)
  let X := ({x,q} : Finset (Fin 67)).filter (Bare G v)
  obtain ⟨d,hd,hUnique⟩ := hUniqueLow
  have hB1 : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    have hrA := mem_of_mem_erase (mem_filter.mp hr).1
    have hsA := mem_of_mem_erase (mem_filter.mp hs).1
    have hrBare := (mem_filter.mp hr).2
    have hsBare := (mem_filter.mp hs).2
    have hrK := hAout r hrA
    have hsK := hAout s hsA
    have hrLow : r ∉ H := by intro hrH; exact hrK (hSelected r hrH hrBare.1)
    have hsLow : s ∉ H := by intro hsH; exact hsK (hSelected s hsH hsBare.1)
    have hre := hUnique r ⟨hrLow,hrK,hrBare⟩
    have hse := hUnique s ⟨hsLow,hsK,hsBare⟩
    exact hre.trans hse.symm
  have hX1 : X.card ≤ 1 := by
    by_contra hn
    have hX2 : 2 ≤ X.card := by omega
    have hSub : X ⊆ ({x,q} : Finset (Fin 67)) := filter_subset _ _
    have hEq : X = ({x,q} : Finset (Fin 67)) := by
      apply eq_of_subset_of_card_le hSub
      rw [card_pair hxq]
      exact hX2
    have hxX : x ∈ X := by rw [hEq]; simp
    have hqX : q ∈ X := by rw [hEq]; simp
    exact hNoBoth ⟨(mem_filter.mp hxX).2.1,(mem_filter.mp hqX).2.1⟩
  have hSub : (insert x (insert q (A.erase a))).filter (Bare G v) ⊆ X ∪ B := by
    intro r hr
    have hrJ := (mem_filter.mp hr).1
    have hrBare := (mem_filter.mp hr).2
    rcases mem_insert.mp hrJ with rfl | hrJ
    · exact mem_union_left _ (mem_filter.mpr ⟨by simp,hrBare⟩)
    rcases mem_insert.mp hrJ with rfl | hrJ
    · exact mem_union_left _ (mem_filter.mpr ⟨by simp,hrBare⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hrJ,hrBare⟩)
  have hh := card_le_card hSub
  have hu := card_union_le X B
  change ((insert x (insert q (A.erase a))).filter (Bare G v)).card ≤ 2
  omega

#print axioms thirteen_ten_root_private_swap_two_contact_cap_round4
end
end Erdos151.Order67.ElevenHighThirteen
