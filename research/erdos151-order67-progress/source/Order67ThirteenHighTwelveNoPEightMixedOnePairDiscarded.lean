import Order67ThirteenHighTwelveNoPEightMixedOnePairSingleGrade
import Order67PEmptyEightOnePairLowProjection

/-! Named high witnesses must meet one of the mixed root's three discarded spokes. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem pure_witness_meets_discarded {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p w : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hwH : w ∈ H) (hwp : w ≠ p) (hMiss : ¬ G.Adj p w) (hPure : PureAt G w)
    (hCap : bareContacts G K.anchors w ≤ 2)
    (hEither : w ∈ K.anchors ∨ 2 ≤ bareContacts G (K.anchors ∩ H) w) :
    ∃ x ∈ ((lows H).filter (Bare G u)) \ K.anchors, Bare G x w := by
  let C := (lows H).filter (Bare G u)
  have hMeet : ∃ x ∈ C, G.Adj w x := by
    by_contra! hn
    have hClique := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
    have hpM : p ∈ H.filter (fun y => ∀ x ∈ C, ¬ G.Adj y x) :=
      mem_filter.mpr ⟨hpH,fun x hx h => hup.2 ⟨x,(mem_filter.mp hx).2.1.symm,h.symm⟩⟩
    have hwM : w ∈ H.filter (fun y => ∀ x ∈ C, ¬ G.Adj y x) := mem_filter.mpr ⟨hwH,hn⟩
    exact hMiss (hClique hpM hwM hwp.symm)
  obtain ⟨x,hx,hwx⟩ := hMeet
  have hBare := hPure x hwx
  have hxH := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hxJ : x ∉ K.anchors := by
    intro hh
    rcases hEither with hwJ | hwTwo
    · exact K.indep hwJ hh hwx.ne hwx
    · have hSub : insert x ((K.anchors ∩ H).filter (Bare G w)) ⊆ K.anchors.filter (Bare G w) :=
        insert_subset (mem_filter.mpr ⟨hh,hBare⟩) (filter_subset_filter _ inter_subset_left)
      have h := card_le_card hSub
      rw [card_insert_of_notMem (fun he => hxH (mem_inter.mp (mem_filter.mp he).1).2)] at h
      change bareContacts G (K.anchors ∩ H) w + 1 ≤ bareContacts G K.anchors w at h
      omega
  exact ⟨x,mem_sdiff.mpr ⟨hx,hxJ⟩,flipBare hBare⟩

#print axioms pure_witness_meets_discarded

open Classical in
theorem one_pair_named_low_masks {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {u p b q c r d s : Fin 67} {f : Fin 8 → Fin 67}
    (K : EightMixedProbe G H u p) (Kb : EightMixedProbe G H b q)
    (Kc : EightMixedProbe G H c r) (Kd : EightMixedProbe G H d s)
    (hu8 : spokes G H u = 8) (hf : Function.Injective f) (hfU : ∀ i, f i ≠ u)
    (hMeet : ∀ i, ∃ x ∈ ((lows H).filter (Bare G u)) \ K.anchors, Bare G x (f i))
    (hSel : ∀ i ∈ ({3,4,5,6,7} : Finset (Fin 8)), f i ∈ K.anchors)
    (hSelB : ∀ i ∈ ({0,3,6,7} : Finset (Fin 8)), f i ∈ Kb.anchors)
    (hSelC : ∀ i ∈ ({1,4,5} : Finset (Fin 8)), f i ∈ Kc.anchors)
    (hSelD : ∀ i ∈ ({2,4,5} : Finset (Fin 8)), f i ∈ Kd.anchors)
    (huB : u ∈ Kb.anchors) (huC : u ∈ Kc.anchors) (huD : u ∈ Kd.anchors)
    (hCap : ∀ x ∉ H, bareContacts G K.anchors x ≤ 2)
    (hCapB : ∀ x ∉ H, bareContacts G Kb.anchors x ≤ 2)
    (hCapC : ∀ x ∉ H, bareContacts G Kc.anchors x ≤ 2)
    (hCapD : ∀ x ∉ H, bareContacts G Kd.anchors x ≤ 2)
    (h04 : Bare G (f 0) (f 4)) (h05 : Bare G (f 0) (f 5))
    (h13 : Bare G (f 1) (f 3)) (h23 : Bare G (f 2) (f 3))
    (h16 : Bare G (f 1) (f 6)) (h27 : Bare G (f 2) (f 7)) : False := by
  let C := (lows H).filter (Bare G u)
  let D := C \ K.anchors
  have hC8 : C.card = 8 := hu8
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C K.anchors
    have he : C ∩ K.anchors = (K.anchors \ H).filter (Bare G u) := by
      ext x
      simp [C,lows]
      tauto
    rw [he,hC8] at hh
    change D.card + bareContacts G (K.anchors \ H) u = 8 at hh
    have hr := K.retained
    omega
  apply ThirteenHighThirteen.eight_one_pair_low_masks_impossible (G := G) (f := f) hD3 hMeet
  intro x hx
  obtain ⟨hxLow,hux⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have hxH := (mem_sdiff.mp hxLow).2
  have hA := (ThirteenHighThirteen.eight_one_pair_mask_cap (G := G) (x := x) hf {3,4,5,6,7} hSel).trans (hCap x hxH)
  have hB := ThirteenHighThirteen.eight_one_pair_mask_cap_add_one hf {0,3,6,7} hSelB huB (flipBare hux) (fun i _ => hfU i)
  have hC := ThirteenHighThirteen.eight_one_pair_mask_cap_add_one hf {1,4,5} hSelC huC (flipBare hux) (fun i _ => hfU i)
  have hD := ThirteenHighThirteen.eight_one_pair_mask_cap_add_one hf {2,4,5} hSelD huD (flipBare hux) (fun i _ => hfU i)
  have hB2 := hCapB x hxH
  have hC2 := hCapC x hxH
  have hD2 := hCapD x hxH
  exact ⟨hA,by omega,by omega,by omega,ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h04,
    ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h05,ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h13,
    ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h23,ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h16,
    ThirteenHighThirteen.eight_one_pair_mask_bare_pair_cap h27⟩

#print axioms one_pair_named_low_masks
end Erdos151.Order67.EightMixedProbe
