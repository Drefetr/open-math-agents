import Order67ThirteenHighTwelveThreeMarkCycleOriginal
import Order67ThirteenHighTwelveSmallMaskPopcount

/-! Every independent eight-high support containing the three marks is one of four alternating halves. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveSupport (encodeRow encodeRow_lt encodeRow_test pop13_small_mask_card)
open RankTwelveWord (pop13)
open ThreeMarkCycles (step)
open scoped Classical

def alternatingMask (c : Fin 4) : Nat := [341,677,346,682][c.val]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem five_without_successors : ∀ (s : Bool) (n : Fin 1024), pop13 n.val = 5 →
    (∀ i : Fin 10, n.val.testBit i.val = true → n.val.testBit (step s i).val = false) →
    ∃ c : Fin 4, n.val = alternatingMask c := by decide +kernel

theorem four_supports_of_cycle_labels {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hM : M.card = 3) (s : Bool) (f : Fin 10 ↪ Fin 67) (hImg : univ.map f = H \ M)
    (hEdge : ∀ i, Bare G (f i) (f (step s i))) :
    ∃ family : Fin 4 → Finset (Fin 67), ∀ S ⊆ H, G.IsIndepSet S → S.card = 8 → M ⊆ S →
      ∃ c, S = family c := by
  let family (c : Fin 4) := M ∪ ((univ : Finset (Fin 10)).filter
    (fun i : Fin 10 => (alternatingMask c).testBit i.val = true)).map f
  refine ⟨family,?_⟩
  intro S hS hInd hCard hMS
  let m := encodeRow (fun i : Fin 10 => decide (f i ∈ S))
  let T := (univ : Finset (Fin 10)).filter (fun i => f i ∈ S)
  have hBit (i : Fin 10) : m.testBit i.val = true ↔ f i ∈ S := by simp [m,encodeRow_test]
  have hf (i : Fin 10) : f i ∈ H \ M := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hImageT : T.map f = S \ M := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_sdiff.mpr ⟨(mem_filter.mp hi).2,(mem_sdiff.mp (hf i)).2⟩
    · intro hv
      obtain ⟨hvS,hvM⟩ := mem_sdiff.mp hv
      have hu : v ∈ univ.map f := hImg.symm ▸ mem_sdiff.mpr ⟨hS hvS,hvM⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hu
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hvS⟩,rfl⟩
  have hT : T.card = 5 := by
    have hh := congrArg Finset.card hImageT
    rw [card_map,card_sdiff_of_subset hMS,hCard,hM] at hh
    exact hh
  have hBound : m < 2^10 := encodeRow_lt _
  have hPop : pop13 m = 5 := by
    rw [pop13_small_mask_card (by decide : 10 ≤ 13) hBound]
    simpa only [hBit] using hT
  have hClear (i : Fin 10) (hi : m.testBit i.val = true) : m.testBit (step s i).val = false := by
    apply Bool.eq_false_iff.mpr
    intro hj
    exact hInd ((hBit i).mp hi) ((hBit _).mp hj) (hEdge i).1.ne (hEdge i).1
  obtain ⟨c,he⟩ := five_without_successors s ⟨m,hBound⟩ hPop hClear
  change m = alternatingMask c at he
  have ht : T = (univ : Finset (Fin 10)).filter (fun i : Fin 10 => (alternatingMask c).testBit i.val = true) := by
    ext i
    simp only [T,mem_filter,mem_univ,true_and,← he,hBit]
  refine ⟨c,?_⟩
  change S = M ∪ _
  rw [← ht,hImageT]
  ext v
  by_cases hv : v ∈ M
  · simp [hv,hMS hv]
  · simp [hv]

theorem three_marks_regular_four_supports {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ family : Fin 4 → Finset (Fin 67), ∀ S ⊆ H, G.IsIndepSet S → S.card = 8 →
      H.filter (fun z => spokes G H z = 8) ⊆ S → ∃ c, S = family c := by
  obtain ⟨s,f,hi,he⟩ := three_marks_all_nine_seven_actual_cycle_labels ctx hH hAlpha h hm hRows
  exact four_supports_of_cycle_labels hm s f hi he

#print axioms four_supports_of_cycle_labels
#print axioms three_marks_regular_four_supports
end Erdos151.Order67.AfterIsolation
