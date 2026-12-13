import Order67ThirteenHighTwelveLeafCorePhysicalSupports
import Order67ThirteenHighTwelveLeafCoreMarkDrop
import Order67ThirteenHighTwelveLeafCoreDegreeTwoGeometry
import Order67ThirteenHighTwelveLeafCoreUnseenLeaf

/-! A marked probe and the zero-excess grade-nine probes force an actual isolated leaf edge. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankElevenLowIncidence (highMask)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem leaf_core_physical_regular_eight {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (hIrr : ∃ z ∈ H \ (H.filter fun z => spokes G H z = 8), bareContacts G H z ≠ 2)
    (hWidth : ∀ J : Finset (Fin 67), G.IsIndepSet J →
      ((J ∩ H) \ (H.filter (fun z => spokes G H z = 8))).card ≤ 5 ∧
      ((J ∩ H).filter (fun z => bareDegree G z=9)).card ≤ 4)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 →
      (bareContacts G H z = 1 ∨ bareContacts G H z = 2 ∧ bareDegree G z = 9))
    {x : Fin 67} (hx : x ∈ H) (hx9 : bareDegree G x = 9) :
    let M := H.filter (fun z => spokes G H z = 8)
    let F := (H \ M).filter (fun z => bareContacts G H z=2)
    F.card=8 ∧ ∀ z ∈ F, bareContacts G F z=2 := by
  intro M F
  let U := H \ M
  have hOff (j : Fin 67) (hj : j ∈ U) : spokes G H j ≠ 8 := fun he =>
    (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he⟩)
  have hD (j : Fin 67) (hj : j ∈ U) : bareContacts G H j=1 ∨ bareContacts G H j=2 :=
    (hRows j (mem_sdiff.mp hj).1 (hOff j hj)).imp_right And.left
  have hIso (j : Fin 67) (hj : j ∈ M) (z : Fin 67) (hz : z ∈ H) : ¬ Bare G j z :=
    fun hb => (h.1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1 z hz hb.1
  have hMc : M.card=3 := hm
  have hUc : U.card=10 := by change (H \ M).card=10; rw [card_sdiff_of_subset (filter_subset _ _),hH,hMc]
  have hx8 : spokes G H x ≠ 8 := fun he => (by omega : bareDegree G x ≠ 8) (marked_grade h x hx he)
  have hxU : x ∈ U := mem_sdiff.mpr ⟨hx,fun hxM => hx8 (mem_filter.mp hxM).2⟩
  have hx2 : bareContacts G H x=2 := by
    have hh := hDeg x hx hx8
    have hs := ctx.spokesCap x hx
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    omega
  obtain ⟨m,hmM⟩ := card_pos.mp (show 0<M.card by omega)
  obtain ⟨l,hl,_,hTwo,hThree⟩ := leaf_core_forces_markdrop ctx hH ha hHigh h hP hm hCap hWidth hRows
    (mem_filter.mp hmM).1 (mem_filter.mp hmM).2
  have hGet (y : Fin 67) (hy : y ∈ U) (hy2 : bareContacts G H y=2) :
      ∃ S : Finset (Fin 67), M ⊆ S ∧ (∀ z ∈ H, Bare G y z → z ∈ S) ∧
        ((U ∩ S).filter (fun z => bareContacts G H z = 1)).card ≤ 1 ∧
        ∀ l ∈ lows H, (highMask G H l ∩ S).card ≤ 2 := by
    have hyH := (mem_sdiff.mp hy).1
    have hy9 : bareDegree G y = 9 := ((hRows y hyH (hOff y hy)).resolve_left (by omega)).2
    obtain ⟨e,hZero,hMarks,hKeep,hLeaf⟩ := leaf_core_physical_support ctx hH ha h hm hDeg hIrr hyH hy9
    have hS : U ∩ (e.J ∩ H) = U ∩ e.J := by
      ext t
      exact ⟨fun ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_inter.mp (mem_inter.mp ht).2).1⟩,
        fun ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_inter.mpr
          ⟨(mem_inter.mp ht).2,(mem_sdiff.mp (mem_inter.mp ht).1).1⟩⟩⟩
    refine ⟨e.J ∩ H,fun t ht => mem_inter.mpr ⟨hMarks ht,(mem_filter.mp ht).1⟩,
      fun z hz hb => mem_inter.mpr ⟨hKeep z hz hb,hz⟩,by rw [hS]; exact hLeaf.le,?_⟩
    intro l hl
    rw [RankTwelveMask.support_mask_card inter_subset_right]
    exact e.selected_high_low_capacity hZero hl
  obtain ⟨v,hv,w,hw,hv1,hw1,hb⟩ :=
    leaf_core_markdrop_forces_adjacent_leaves hIso hD ⟨x,hxU,hx2⟩ hGet hl hTwo hThree
  have hL := (three_mark_degree_two_root_leaves ctx hH ha h hm hDeg hIrr hx hx9).2.1
  exact leaf_core_remove_leaf_edge hIso hUc hL hD hv hw hv1 hw1 hb

#print axioms leaf_core_physical_regular_eight
end Erdos151.Order67.AfterIsolation
