import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairLowCapRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairOtherMeetRound4
import Order67ThirteenHighTwelveNoPEightMixedBareExists
/-! Five single leaves cannot meet the three discarded low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_one_pair_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM2 : (noPEightPairMembers G H).card = 2) : False := by
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_eight_has_bare_mixed_edge ctx hH hAlpha hP h8
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup.1
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  let L := X.biUnion F
  let C := (lows H).filter (Bare G u)
  let D := C \ K.anchors
  let A := L \ F p
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have huF : u ∈ F p := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
  have huL : u ∈ L := mem_biUnion.mpr ⟨p,hpX,huF⟩
  have huNotA : u ∉ A := fun h => (mem_sdiff.mp h).2 huF
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 8 from h8,hH]
  have hSingle := no_p_eight_one_isolate_one_pair_five_singles_round4 ctx hH hAlpha hP h8 hI1 hM2
  have hFp1 : (F p).card = 1 := hSingle p hpX
  have hDis : (X : Set (Fin 67)).PairwiseDisjoint F := fun q hq r hr hqr =>
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1 hqr
  have hL5 : L.card = 5 := by
    change (X.biUnion F).card = 5
    rw [card_biUnion hDis]
    calc
      _ = ∑ _q ∈ X, (1 : Nat) := sum_congr rfl (fun q hq => hSingle q hq)
      _ = 5 := by simp [hX5]
  have hFsub : F p ⊆ L := fun t ht => mem_biUnion.mpr ⟨p,hpX,ht⟩
  have hA4 : A.card = 4 := by
    have hh := card_sdiff_add_card_inter L (F p)
    rw [inter_eq_right.mpr hFsub] at hh
    change A.card + (F p).card = L.card at hh
    omega
  have hC8 : C.card = 8 := hu8
  have hCEq : C ∩ K.anchors = (K.anchors \ H).filter (Bare G u) := by
    ext t
    simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hCJ5 : (C ∩ K.anchors).card = 5 := by rw [hCEq]; exact K.retained
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C K.anchors
    change D.card + (C ∩ K.anchors).card = C.card at hh
    omega
  have hMeet := K.one_isolate_pair_other_leaves_meet_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1 hM2
  have hExists (y : Fin 67) : ∃ l, y ∈ A → l ∈ D ∧ Bare G y l := by
    by_cases hyA : y ∈ A
    · obtain ⟨l,hl,hyl⟩ := hMeet y hyA
      exact ⟨l,fun _ => ⟨hl,hyl⟩⟩
    · exact ⟨y,fun h => False.elim (hyA h)⟩
  choose f hf using hExists
  have hMap : ∀ y ∈ A, f y ∈ D := fun y hy => (hf y hy).1
  have hInj : Set.InjOn f ↑A := by
    intro x hx y hy he
    by_contra hxy
    have hxL := (mem_sdiff.mp hx).1
    have hyL := (mem_sdiff.mp hy).1
    have hxNeU : x ≠ u := fun h => huNotA (h ▸ hx)
    have hyNeU : y ≠ u := fun h => huNotA (h ▸ hy)
    have hxBare := (hf x hx).2
    have hyBare := (hf y hy).2
    have hfD := (hf x hx).1
    have hfC := (mem_sdiff.mp hfD).1
    have hfH : f x ∉ H := (mem_sdiff.mp (mem_filter.mp hfC).1).2
    have huBare := (mem_filter.mp hfC).2
    have hSub : ({u,x,y} : Finset (Fin 67)) ⊆ L.filter (Bare G (f x)) := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨huL,flipBare huBare⟩
      · exact mem_filter.mpr ⟨hxL,flipBare hxBare⟩
      · apply mem_filter.mpr
        refine ⟨hyL,?_⟩
        rw [he]
        exact flipBare hyBare
    have h3 : ({u,x,y} : Finset (Fin 67)).card = 3 := by simp [Ne.symm hxNeU,Ne.symm hyNeU,hxy]
    have hh := card_le_card hSub
    rw [h3] at hh
    change 3 ≤ bareContacts G L (f x) at hh
    have hc := no_p_eight_one_isolate_pair_low_leaf_cap_round4 ctx hH hAlpha hP h8 hI1 hM2 (f x) hfH
    change bareContacts G L (f x) ≤ 2 at hc
    omega
  have hh := card_le_card_of_injOn f hMap hInj
  omega
#print axioms no_p_eight_one_isolate_one_pair_impossible_round4
end Erdos151.Order67
