import Order67ThirteenHighTwelveSplitCycleFamilyExcluded
import Order67ThirteenHighTwelveSplitCycleOriginalMixed
import Order67ThirteenHighTwelveSplitCycleRealizedBudget

/-! A three-mark graph has an unmarked high whose bare degree inside the highs differs from two. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_three_marks_not_two_regular {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 3 → ∃ z ∈ H \ M, bareContacts G H z ≠ 2 := by
  intro H M hm
  by_contra! hReg
  have hTwo (z : Fin 67) (hz : z ∈ H) (hOff : spokes G H z ≠ 8) : bareContacts G H z = 2 :=
    hReg z (mem_sdiff.mpr ⟨hz,fun hzM => hOff (mem_filter.mp hzM).2⟩)
  obtain ⟨f,hf,hEdges,hCount⟩ := rank_twelve_original_split_cycle_mixed_eights_le_two hG hc hn ha hm hTwo
  let E := univ.filter fun i : Fin 10 => bareDegree G (f i) = 8
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hLarge
    exact hz (mem_filter.mpr ⟨mem_univ _,hLarge⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  obtain ⟨hGrades,z,hzH,hz6,hz8⟩ := rank_twelve_original_two_regular_grades_eight_nine hG hc hn ha hm hTwo
  change spokes G H z = 6 at hz6
  have hCap (z : Fin 67) (hz : z ∈ H) := (hGrades z hz).2
  have hU (i : Fin 10) : f i ∈ H \ M := hf ▸ mem_image_of_mem f (mem_univ i)
  have hOff (i : Fin 10) : spokes G H (f i) ≠ 8 := fun he =>
    (mem_sdiff.mp (hU i)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hU i)).1,he⟩)
  have hE (i : Fin 10) : i ∈ E ↔ spokes G H (f i) = 6 := by
    have h2 := hTwo (f i) (mem_sdiff.mp (hU i)).1 (hOff i)
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (f i)
    simp only [E,mem_filter,mem_univ,true_and]
    omega
  have hPos : 0 < E.card := by
    have hzM : z ∉ M := fun hz => (by omega : spokes G H z ≠ 8) (mem_filter.mp hz).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hf.symm ▸ (mem_sdiff.mpr ⟨hzH,hzM⟩ : z ∈ H \ M))
    exact card_pos.mpr ⟨i,(hE i).mpr hz6⟩
  have hcE : E.card ≤ 2 := by
    have hSub : E.image f ⊆ (H \ M).filter fun z => bareDegree G z = 8 := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨hU i,(mem_filter.mp hi).2⟩
    have hLe := card_le_card hSub
    rw [card_image_of_injective _ f.injective] at hLe
    exact hLe.trans hCount
  have hNine (i : Fin 10) (hi : i ∉ E) : bareDegree G (f i) = 9 ∧ spokes G H (f i) = 7 := by
    have hb := hGrades (f i) (mem_sdiff.mp (hU i)).1
    have hne : bareDegree G (f i) ≠ 8 := fun eq => hi (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have h2 := hTwo (f i) (mem_sdiff.mp (hU i)).1 (hOff i)
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (f i)
    omega
  have hSp (i : Fin 10) : spokes G H (f i) = if i ∈ E then 6 else 7 := by
    by_cases hi : i ∈ E
    · simpa [hi] using (hE i).mp hi
    · simpa [hi] using (hNine i hi).2
  apply split_cycle_private_family_impossible hH hm (filter_subset _ _) f hf hEdges E hPos hcE hSp
  · intro i hi
    exact mixed_two_regular_root_three_private_lows ctx hH ha h hm hCap hTwo
      (mem_sdiff.mp (hU i)).1 (hNine i hi).1 (hNine i hi).2
  · intro z hz
    exact ⟨(mem_filter.mp hz).2,few_marks_grade_nine_private_low ctx hH ha h hCap hm.le
      (mem_filter.mp hz).1 (mem_filter.mp hz).2⟩
  · intro i hi
    exact rank_twelve_exists_realized_cycle_support ctx hH ha h hm hCap hTwo
      (mem_sdiff.mp (hU i)).1 (hNine i hi).1

#print axioms rank_twelve_original_three_marks_not_two_regular
end Erdos151.Order67.AfterIsolation
