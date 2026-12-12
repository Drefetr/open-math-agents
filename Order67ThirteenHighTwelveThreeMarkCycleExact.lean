import Order67ThirteenHighTwelveThreeMarkCycleOriginal
import Order67ThirteenHighTwelveThreeMarksNineSevenPure

/-! Exact ordinary and bare adjacency on all ten unmarked highs in the regular case. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ThreeMarkCycles (step)
open scoped Classical

private theorem cycle_degree_two : ∀ split : Bool, ∀ i : Fin 10,
    (univ.filter (fun j : Fin 10 => step split i = j ∨ step split j = i)).card = 2 := by
  decide +kernel

theorem three_marks_all_nine_seven_exact_cycles {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ (split : Bool) (f : Fin 10 ↪ Fin 67),
      univ.map f = H \ H.filter (fun z => spokes G H z = 8) ∧
      ∀ i j, (Bare G (f i) (f j) ↔ step split i = j ∨ step split j = i) ∧
        (G.Adj (f i) (f j) ↔ step split i = j ∨ step split j = i) := by
  obtain ⟨split,f,hImg,hEdge⟩ := three_marks_all_nine_seven_actual_cycle_labels ctx hH hAlpha h hm hRows
  have hMem (i : Fin 10) : f i ∈ H \ H.filter (fun z => spokes G H z = 8) :=
    hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hHigh (i : Fin 10) : f i ∈ H := (mem_sdiff.mp (hMem i)).1
  have hUnmark (i : Fin 10) : spokes G H (f i) ≠ 8 :=
    fun he => (mem_sdiff.mp (hMem i)).2 (mem_filter.mpr ⟨hHigh i,he⟩)
  refine ⟨split,f,hImg,?_⟩
  intro i j
  let N := univ.filter (fun k : Fin 10 => step split i = k ∨ step split k = i)
  have hSub : N.map f ⊆ H.filter (Bare G (f i)) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    refine mem_filter.mpr ⟨hHigh k,?_⟩
    rcases (mem_filter.mp hk).2 with he | he
    · exact he ▸ hEdge i
    · exact he ▸ RankTwelveCrossing.flipBare (hEdge k)
  have hCount : bareContacts G H (f i) = 2 := by
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (f i)
    obtain ⟨hb,hs⟩ := hRows _ (hHigh i) (hUnmark i)
    omega
  have hEq : N.map f = H.filter (Bare G (f i)) := by
    apply eq_of_subset_of_card_le hSub
    rw [card_map]
    change bareContacts G H (f i) ≤ N.card
    rw [hCount,show N.card = 2 from cycle_degree_two split i]
  have hb : Bare G (f i) (f j) ↔ step split i = j ∨ step split j = i := by
    constructor
    · intro ha
      have hh : f j ∈ N.map f := hEq.symm ▸ mem_filter.mpr ⟨hHigh j,ha⟩
      obtain ⟨k,hk,he⟩ := mem_map.mp hh
      exact f.injective he ▸ (mem_filter.mp hk).2
    · intro hj
      exact (mem_filter.mp (hSub (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩))).2
  have hPure := three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows (hHigh i) (hUnmark i)
  exact ⟨hb,⟨fun ha => hb.mp (hPure _ ha),fun hh => (hb.mpr hh).1⟩⟩

#print axioms three_marks_all_nine_seven_exact_cycles
end Erdos151.Order67.AfterIsolation
