import Order67ThirteenHighTwelveCycleTenMixedExcluded
import Order67ThirteenHighTwelveSplitCycleMixedSupportBound
import Order67ThirteenHighTwelveThreeMarksMixedTwoRegularIncidence

/-! The actual mixed two-regular core is the disjoint four- and six-cycle. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem rank_twelve_original_split_cycle_mixed_eights_le_two {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
    ∃ f : Fin 10 ↪ Fin 67, univ.image f = H \ M ∧
      (∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j)) ∧
      ((H \ M).filter fun z => bareDegree G z = 8).card ≤ 2 := by
  intro H M hm hTwo
  have hIso : Conclusion G H :=
    original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  have hH : H.card = 13 := hc
  have hGrade := (rank_twelve_original_two_regular_grades_eight_nine hG hc hn ha hm hTwo).1
  have hCap (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := (hGrade z hz).2
  have hGradeExact (z : Fin 67) (hz : z ∈ H) :
      bareDegree G z = 8 ∨ bareDegree G z = 9 := by
    have hg := hGrade z hz
    omega
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  obtain ⟨x,hxH,y,hyH,hxy,hNon,hxLower,hyLower⟩ :=
    original_positive_marks_independent_large_pair hG hc hn ha (show 1 ≤ M.card by omega)
  have hx9 : bareDegree G x = 9 := (hCap x hxH).antisymm hxLower
  have hy9 : bareDegree G y = 9 := (hCap y hyH).antisymm hyLower
  have hSeven (z : Fin 67) (hz : z ∈ H) (hz9 : bareDegree G z = 9) :
      spokes G H z = 7 := by
    have hz8 : spokes G H z ≠ 8 := by
      intro hz8
      have hg := marked_grade hIso z hz hz8
      omega
    have ht := hTwo z hz hz8
    have hs := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  have hRoot (z : Fin 67) (hz : z ∈ H \ M) (hz9 : bareDegree G z = 9) :
      Nonempty (RegularCycleSupport G H M z) := by
    have hzH := (mem_sdiff.mp hz).1
    have hzOff : spokes G H z ≠ 8 := by
      intro he
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzH,he⟩)
    exact exists_regular_cycle_support ctx hH ha hIso hm hCap hTwo hzH hz9
  obtain ⟨e,hxOut,hJ,hWidth,hMarks,hRetained,hDeficit,hRaw,hCross,hLowSum⟩ :=
    three_marks_two_regular_nine_seven_root_incidence ctx hH ha hIso hm hCap hTwo
      hxH hx9 (hSeven x hxH hx9)
  let S := e.J ∩ H
  let L := S \ M
  let R := H \ e.J
  have hMsub : M ⊆ H := filter_subset _ _
  have hMJ : M ⊆ e.J := by
    have hh := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at hh
    change (M \ e.J).card + e.markCount = M.card at hh
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hMS : M ⊆ S := fun z hz => mem_inter.mpr ⟨hMJ hz,hMsub hz⟩
  have hSc : S.card = 8 := hWidth
  have hLc : L.card = 5 := by
    change (S \ M).card = 5
    rw [card_sdiff_of_subset hMS,hSc,hm]
  have hRc : R.card = 5 := by
    have hh := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hh
    change R.card + S.card = H.card at hh
    omega
  have hLR : Disjoint L R := disjoint_left.mpr (fun z hzL hzR =>
    (mem_sdiff.mp hzR).2 (mem_inter.mp (mem_sdiff.mp hzL).1).1)
  have dL (z : Fin 67) (hz : z ∈ L) : bareContacts G R z = 2 := by
    obtain ⟨hzS,hzM⟩ := mem_sdiff.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
    have hb := hTwo z hzH (fun he => hzM (mem_filter.mpr ⟨hzH,he⟩))
    have hFilter : R.filter (Bare G z) = H.filter (Bare G z) := by
      ext w
      constructor
      · intro hw
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
      · intro hw
        obtain ⟨hwH,hzw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwH,fun hwJ => e.independent hzJ hwJ hzw.1.ne hzw.1⟩,hzw⟩
    change (R.filter (Bare G z)).card = 2
    rw [hFilter]
    change bareContacts G H z = 2
    exact hb
  have dR (z : Fin 67) (hz : z ∈ R) : bareContacts G L z = 2 := by
    have hFilter : L.filter (Bare G z) = S.filter (Bare G z) := by
      ext w
      constructor
      · intro hw
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
      · intro hw
        obtain ⟨hwS,hzw⟩ := mem_filter.mp hw
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwS,?_⟩,hzw⟩
        intro hwM
        exact (hIso.1 w (hMsub hwM) (mem_filter.mp hwM).2).1 z (mem_sdiff.mp hz).1 hzw.1.symm
    change (L.filter (Bare G z)).card = 2
    rw [hFilter]
    exact hCross z hz
  obtain ⟨split,f,hImageMap,hEdge⟩ := ThreeMarkCycles.label_two_regular_five_cut L R hLR hLc hRc dL dR
  have hImage : univ.image f = H \ M := by
    have hh : univ.map f = L ∪ R := hImageMap
    have hrange : L ∪ R = H \ M := by
      ext z
      by_cases hzJ : z ∈ e.J
      · simp [L,R,S,hzJ]
      · have hzM : z ∉ M := fun hzM => hzJ (hMJ hzM)
        simp [L,R,S,hzJ,hzM]
    have hImageMap' : univ.image f = L ∪ R := by
      simpa only [map_eq_image] using hh
    exact hImageMap'.trans hrange
  cases split with
  | true =>
    have hEdges : ∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j) := by
      intro i j hij
      rcases hij with hij | hji
      · have hb := hEdge i
        exact hij ▸ hb
      · have hb := hEdge j
        exact RankTwelveCrossing.flipBare (hji ▸ hb)
    have hEight := split_cycle_labelled_supports_eights_le_two rfl hm hH hIso hTwo hGradeExact f hImage hEdges
      ⟨y,mem_sdiff.mpr ⟨hyH,fun hyM => by
        have := marked_grade hIso y hyH (mem_filter.mp hyM).2
        omega⟩,hy9⟩ hRoot
    exact ⟨f,hImage,hEdges,hEight⟩
  | false =>
    have hCycle : ∀ i j, cycle10Adj i j → G.Adj (f i) (f j) := by
      intro i j hij
      rcases hij with hij | hji
      · have hsij : ThreeMarkCycles.step false i = j := by
          apply Fin.ext
          change (i.val + 1) % 10 = j.val
          exact hij
        have hb := hEdge i
        exact hsij ▸ hb.1
      · have hsji : ThreeMarkCycles.step false j = i := by
          apply Fin.ext
          change (j.val + 1) % 10 = i.val
          exact hji
        have hb := hEdge j
        exact (hsji ▸ hb.1).symm
    exact False.elim (rank_twelve_original_two_regular_cycle_ten_impossible hG hc hn ha hm hTwo f hImage hCycle)

#print axioms rank_twelve_original_split_cycle_mixed_eights_le_two
end Erdos151.Order67.AfterIsolation
