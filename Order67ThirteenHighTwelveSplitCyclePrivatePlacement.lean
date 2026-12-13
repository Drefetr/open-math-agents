import Order67ThirteenHighTwelveSplitCycleOriginalMixed
import Order67ThirteenHighTwelveSplitCyclePrivateLabels

/-! The four-cycle has exactly one grade-eight high and the six-cycle has at most one. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_split_cycle_grade_eight_placement {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
    ∃ f : Fin 10 ↪ Fin 67, univ.image f = H \ M ∧
      (∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j)) ∧
      splitGradePlacement (univ.filter fun i => bareDegree G (f i) = 8) := by
  intro H M hm hTwo
  obtain ⟨f,hf,hEdges,hCount⟩ := rank_twelve_original_split_cycle_mixed_eights_le_two hG hc hn ha hm hTwo
  refine ⟨f,hf,hEdges,?_⟩
  let E := univ.filter fun i : Fin 10 => bareDegree G (f i) = 8
  let p (z : Fin 67) := (highBarePrivateFiber G H z).card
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
  have getRow (i : Fin 10) (hi : i ∉ E) := exists_regular_cycle_support ctx hH ha h hm hCap hTwo
    (mem_sdiff.mp (hU i)).1 (hNine i hi).1
  have hp (i : Fin 10) : splitNinePrivateFloor E i ≤ p (f i) := by
    by_cases hi : i ∈ E
    · simp [splitNinePrivateFloor,hi]
    · unfold splitNinePrivateFloor
      rw [if_neg hi]
      split
      next =>
        exact mixed_two_regular_root_three_private_lows ctx hH ha h hm hCap hTwo
          (mem_sdiff.mp (hU i)).1 (hNine i hi).1 (hNine i hi).2
      next hNone =>
        obtain ⟨A⟩ := getRow i hi
        obtain ⟨hT,_,hOverlap⟩ := split_support_private_labels A hm f hf hEdges hE
        let T := univ.filter fun j : Fin 10 => f j ∈ A.S
        have hO : i ∉ T := fun hin => A.omits (mem_filter.mp hin).2
        have hND : ¬ Disjoint T E := fun hd => hNone
          (List.any_eq_true.mpr ⟨T,hT,decide_eq_true ⟨hO,hd⟩⟩)
        exact (A.charge (hOverlap hND)).1
  have hmP (z : Fin 67) (hz : z ∈ M) : 1 ≤ p z := few_marks_grade_nine_private_low
    ctx hH ha h hCap hm.le (mem_filter.mp hz).1 (mem_filter.mp hz).2
  apply split_cycle_private_grade_placement E hPos hcE
  intro i hi
  obtain ⟨A⟩ := getRow i hi
  let T := univ.filter fun j : Fin 10 => f j ∈ A.S
  obtain ⟨hT,hCountT,hCharge⟩ := split_support_private_labels A hm f hf hEdges hE
  refine ⟨T,hT,fun hin => A.omits (mem_filter.mp hin).2,hCountT,?_⟩
  by_cases hd : Disjoint T E
  · exact Or.inl hd
  · exact Or.inr (split_support_private_cost_le A hm f hf hp hmP (hCharge hd))

#print axioms rank_twelve_original_split_cycle_grade_eight_placement
end Erdos151.Order67.AfterIsolation
