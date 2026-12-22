import Order67ThirteenHighTwelveThreeMarkCycleLabels
import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence

/-! The regular three-mark alternative has a spanning ten-cycle or disjoint four- and six-cycles on its actual unmarked highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem three_marks_all_nine_seven_actual_cycle_labels {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ (split : Bool) (f : Fin 10 ↪ Fin 67),
      univ.map f = H \ H.filter (fun z => spokes G H z = 8) ∧
      ∀ i, Bare G (f i) (f (ThreeMarkCycles.step split i)) := by
  let M := H.filter fun z => spokes G H z = 8
  have hM : M ⊆ H := filter_subset _ _
  have hMc : M.card = 3 := hm
  have hUc : (H \ M).card = 10 := by rw [card_sdiff_of_subset hM,hH,hMc]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (H \ M).card by omega)
  obtain ⟨hxH,hxM⟩ := mem_sdiff.mp hx
  have hx8 : spokes G H x ≠ 8 := fun he => hxM (mem_filter.mpr ⟨hxH,he⟩)
  obtain ⟨e,_,_,hw,hk,_,_,_,hCross,_⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let S := e.J ∩ H
  let L := S \ M
  let R := H \ e.J
  have hMJ : M ⊆ e.J := by
    have he := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at he
    change (M \ e.J).card + e.markCount = M.card at he
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hMS : M ⊆ S := fun v hv => mem_inter.mpr ⟨hMJ hv,hM hv⟩
  have hSc : S.card = 8 := hw
  have hLc : L.card = 5 := by change (S \ M).card = 5; rw [card_sdiff_of_subset hMS,hSc,hMc]
  have hRc : R.card = 5 := by
    have he := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at he
    change R.card + S.card = H.card at he
    omega
  have hLR : Disjoint L R := disjoint_left.mpr (fun v hl hr =>
    (mem_sdiff.mp hr).2 (mem_inter.mp (mem_sdiff.mp hl).1).1)
  have dL (v : Fin 67) (hv : v ∈ L) : bareContacts G R v = 2 := by
    obtain ⟨hvS,hvM⟩ := mem_sdiff.mp hv
    obtain ⟨hvJ,hvH⟩ := mem_inter.mp hvS
    obtain ⟨hb,hs⟩ := hRows v hvH (fun he => hvM (mem_filter.mpr ⟨hvH,he⟩))
    have he : R.filter (Bare G v) = H.filter (Bare G v) := by
      ext z
      constructor
      · intro hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
      · intro hz
        obtain ⟨hzH,hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,fun hzJ => e.independent hvJ hzJ hvz.1.ne hvz.1⟩,hvz⟩
    change (R.filter (Bare G v)).card = 2
    rw [he]
    change bareContacts G H v = 2
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
    omega
  have dR (v : Fin 67) (hv : v ∈ R) : bareContacts G L v = 2 := by
    have he : L.filter (Bare G v) = S.filter (Bare G v) := by
      ext z
      constructor
      · intro hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
      · intro hz
        obtain ⟨hzS,hvz⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS,?_⟩,hvz⟩
        intro hzM
        exact (h.1 z (hM hzM) (mem_filter.mp hzM).2).1 v (mem_sdiff.mp hv).1 hvz.1.symm
    change (L.filter (Bare G v)).card = 2
    rw [he]
    exact hCross v hv
  obtain ⟨split,f,hf,hEdge⟩ := ThreeMarkCycles.label_two_regular_five_cut L R hLR hLc hRc dL dR
  refine ⟨split,f,hf.trans ?_,hEdge⟩
  ext v
  change v ∈ (e.J ∩ H) \ M ∪ (H \ e.J) ↔ v ∈ H \ M
  simp only [mem_union,mem_sdiff,mem_inter]
  by_cases hj : v ∈ e.J
  · simp [hj]
  · have hvm : v ∉ M := fun hv => hj (hMJ hv)
    simp [hj,hvm]

#print axioms three_marks_all_nine_seven_actual_cycle_labels
end Erdos151.Order67.AfterIsolation
