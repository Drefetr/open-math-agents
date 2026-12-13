import Order67ThirteenHighTwelveSplitCycleSupportClasses
import Order67ThirteenHighTwelveCycleTenPairedSupports

/-! Mixed grade eights on the labelled disjoint four- and six-cycles. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open ThreeMarkCycles (step)
open scoped Classical

theorem split_cycle_labelled_supports_eights_le_two {G : SimpleGraph (Fin 67)}
    {H M : Finset (Fin 67)} (hMdef : M = H.filter fun z => spokes G H z = 8)
    (hMcard : M.card = 3) (hH : H.card = 13) (h : Conclusion G H)
    (hTwo : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2)
    (hGrade : ∀ z ∈ H, bareDegree G z = 8 ∨ bareDegree G z = 9)
    (f : Fin 10 ↪ Fin 67) (hImage : univ.image f = H \ M)
    (hEdges : ∀ i j, splitCycleAdjacent i j → Bare G (f i) (f j))
    (hSomeNine : ∃ x ∈ H \ M, bareDegree G x = 9)
    (hRoot : ∀ x ∈ H \ M, bareDegree G x = 9 →
      Nonempty (RegularCycleSupport G H M x)) :
    ((H \ M).filter fun x => bareDegree G x = 8).card ≤ 2 := by
  have hMsub : M ⊆ H := by rw [hMdef]; exact filter_subset _ _
  let grade (i : Fin 10) : Bool := decide (bareDegree G (f i) = 8)
  have hNineIndex : ∃ i : Fin 10, grade i = false := by
    obtain ⟨x,hx,hx9⟩ := hSomeNine
    obtain ⟨i,_,hfi⟩ := mem_image.mp (hImage.symm ▸ hx)
    refine ⟨i,?_⟩
    change decide (bareDegree G (f i) = 8) = false
    rw [hfi]
    simp [hx9]
  have hSupports : ∀ i : Fin 10, grade i = false →
      ∃ b c, i ∉ splitCycleClass b c ∧
        ((splitCycleClass b c).filter fun j => grade j = true).card ≤ 1 := by
    intro i hi
    have hfiU : f i ∈ H \ M := by
      have := mem_image_of_mem f (mem_univ i)
      exact hImage ▸ this
    have hfiH := (mem_sdiff.mp hfiU).1
    have hi8 : bareDegree G (f i) ≠ 8 := by
      have he : decide (bareDegree G (f i) = 8) = false := by simpa [grade] using hi
      exact of_decide_eq_false he
    have hi9 : bareDegree G (f i) = 9 := by
      rcases hGrade (f i) hfiH with he | he
      · exact (hi8 he).elim
      · exact he
    obtain ⟨C⟩ := hRoot (f i) hfiU hi9
    let T : Finset (Fin 10) := univ.filter fun j => f j ∈ C.S
    have hTImage : T.image f = C.S \ M := by
      ext v
      constructor
      · intro hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        have hjS := (mem_filter.mp hj).2
        have hjU : f j ∈ H \ M := by
          have := mem_image_of_mem f (mem_univ j)
          exact hImage ▸ this
        exact mem_sdiff.mpr ⟨hjS,(mem_sdiff.mp hjU).2⟩
      · intro hv
        obtain ⟨hvS,hvM⟩ := mem_sdiff.mp hv
        have hvH := C.sub hvS
        have hvU : v ∈ H \ M := mem_sdiff.mpr ⟨hvH,hvM⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp (hImage.symm ▸ hvU)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hvS⟩,rfl⟩
    have hTcard : T.card = 5 := by
      have he := card_image_of_injective T f.injective
      rw [hTImage,card_sdiff_of_subset C.marks,C.card,hMcard] at he
      omega
    have hTind : splitCycleIndependent T := by
      intro i hi j hj hij hadj
      have hiS := (mem_filter.mp hi).2
      have hjS := (mem_filter.mp hj).2
      have hBare : Bare G (f i) (f j) := by
        rcases hadj with he | he
        · subst j
          exact hEdges i (step true i) (Or.inl rfl)
        · subst i
          exact flipBare (hEdges j (step true j) (Or.inl rfl))
      exact C.indep hiS hjS (fun he => hij (f.injective he)) hBare.1
    have hClassExist : ∃ b c, T = splitCycleClass b c := by
      rcases split_cycle_independent_five_is_parity_class T hTcard hTind with h | h | h | h
      · exact ⟨false,false,h⟩
      · exact ⟨false,true,h⟩
      · exact ⟨true,false,h⟩
      · exact ⟨true,true,h⟩
    obtain ⟨b,c,hClass⟩ := hClassExist
    have hiOmit : i ∉ T := fun hiT => C.omits ((mem_filter.mp hiT).2)
    have hClassOmit : i ∉ splitCycleClass b c := by
      rw [← hClass]
      exact hiOmit
    have hClassEight : ((splitCycleClass b c).filter fun j => grade j = true).card ≤ 1 := by
      have hMap : (T.filter fun j => grade j = true).image f ⊆
          C.S.filter fun z => spokes G H z = 6 := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        have hjT := (mem_filter.mp hj).1
        have hjGrade := (mem_filter.mp hj).2
        have hzS := (mem_filter.mp hjT).2
        have hzU : f j ∈ H \ M := by
          have := mem_image_of_mem f (mem_univ j)
          exact hImage ▸ this
        have hzH := (mem_sdiff.mp hzU).1
        have hzOff : spokes G H (f j) ≠ 8 := by
          intro he
          apply (mem_sdiff.mp hzU).2
          rw [hMdef]
          exact mem_filter.mpr ⟨hzH,he⟩
        have hz8 : bareDegree G (f j) = 8 := by
          have he : decide (bareDegree G (f j) = 8) = true := by simpa [grade] using hjGrade
          exact of_decide_eq_true he
        have hSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) (f j)
        have hContacts := hTwo (f j) hzH hzOff
        exact mem_filter.mpr ⟨hzS,by omega⟩
      have hCard := card_le_card hMap
      rw [card_image_of_injective (T.filter fun j => grade j = true) f.injective] at hCard
      rw [← hClass]
      exact hCard.trans C.sixCount
    exact ⟨b,c,hClassOmit,hClassEight⟩
  have hMask := split_cycle_grade8_mask_bound grade hNineIndex hSupports
  have hMap : (univ.filter fun i : Fin 10 => grade i = true).image f =
      (H \ M).filter fun x => bareDegree G x = 8 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hiGrade := (mem_filter.mp hi).2
      have hiU : f i ∈ H \ M := by
        have := mem_image_of_mem f (mem_univ i)
        exact hImage ▸ this
      have hEq : bareDegree G (f i) = 8 := of_decide_eq_true (by
        change decide (bareDegree G (f i) = 8) = true
        exact hiGrade)
      exact mem_filter.mpr ⟨hiU,hEq⟩
    · intro hx
      obtain ⟨hxU,hx8⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hImage.symm ▸ hxU)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [grade,hx8]⟩,rfl⟩
  have hImageCard := card_image_of_injective (univ.filter fun i : Fin 10 => grade i = true) f.injective
  rw [hMap] at hImageCard
  omega

#print axioms split_cycle_labelled_supports_eights_le_two
end Erdos151.Order67.AfterIsolation
