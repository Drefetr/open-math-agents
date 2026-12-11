import Order67NormalForm
import Order67ThirteenHighElevenThreeNearSuccessors
import Order67EightPrivateMixedSlots

/-! The private-slot deficit excludes exactly three eight-spoke highs at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts fiber fiber_contact enlargesIn induced_local_of_no_enlargement low_holder_seen)

open Classical in
theorem rank_eleven_three_eights_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (isolates G H).card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let L := lows H
  let C := L.filter (Bare G u)
  let W := L \ C
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hCL : C ⊆ L := filter_subset _ _
  have hLow (x : Fin 67) (hx : x ∈ L) : x ∉ H := (mem_sdiff.mp hx).2
  have hDis : Disjoint C H := Finset.disjoint_left.mpr fun x hx => hLow x (hCL hx)
  have hNoLow : ¬enlargesIn G C L := by
    rintro ⟨J,hJL,hJ,hSize,_⟩
    have h := rank_eleven_low_independent_card_le_eight c hAlpha hJ hJL
    omega
  obtain ⟨hDomLow,hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hKeep (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨hxL,hxu⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hLow x hxL⟩,hxu⟩
  have hNo9 (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hn : J.card = 9)
      (ht : (J ∩ H).card ≤ 1) (hr : 7 ≤ bareContacts G (J \ H) u) : False := by
    obtain ⟨K,hChain,h6,_⟩ := rank_eleven_three_eights_near_nine_successor
      c hH hAlpha hThree hu hJ hn (by omega) hr
    have hh := enlargement_chain_high_count (H := H) hChain
    omega
  have hMeet (v : Fin 67) (hv : v ∈ H) : ∀ J ⊆ L, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v := by
    intro J hJL hJ hJ8 hRet
    by_contra! hNone
    have hvJ : v ∉ J := fun h => hLow v (hJL h) hv
    have hMiss (x : Fin 67) (hx : x ∈ J) : ¬G.Adj v x := by
      intro hvx
      exact (Nat.not_lt_of_ge hNone) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩)
    have hI : G.IsIndepSet (insert v J : Finset (Fin 67)) := indep_insert_of_misses hJ hMiss
    have hI9 : (insert v J).card = 9 := by rw [card_insert_of_notMem hvJ,hJ8]
    have hJE : J ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hLow x (hJL (mem_inter.mp hx).1) (mem_inter.mp hx).2
    have hWidth : ((insert v J) ∩ H).card ≤ 1 := by simp [hv,hJE]
    have hLe := card_le_card (inter_subset_inter (Subset.refl C) (subset_insert v J))
    exact hNo9 _ hI hI9 hWidth (hRet.trans (hLe.trans (hKeep _)))
  have hDom (v : Fin 67) (hv : v ∉ C) : ∃ a ∈ C, G.Adj v a := by
    have hPos : 0 < ordinaryContacts G C v := by
      by_cases hvH : v ∈ H
      · exact hMeet v hvH C hCL hC hC8 (by simp [hC8])
      · exact hDomLow v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvH⟩,hv⟩)
    obtain ⟨a,ha⟩ := card_pos.mp hPos
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hRetReplace (a : Fin 67) (ha : a ∈ C) (J : Finset (Fin 67)) (hSub : C.erase a ⊆ J) :
      7 ≤ bareContacts G (J \ H) u := by
    have h := card_le_card (show C.erase a ⊆ C ∩ J from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,hSub hx⟩)
    rw [card_erase_of_mem ha,hC8] at h
    exact h.trans (hKeep J)
  have huC : u ∉ C := fun h => hLow u (hCL h) huH
  have hCover : univ \ C ⊆ W ∪ H := by
    intro v hv
    by_cases hvH : v ∈ H
    · exact mem_union_right _ hvH
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvH⟩,(mem_sdiff.mp hv).2⟩)
  have hNoSafe : ¬ ∃ X : Finset (Fin 67), 14 ≤ X.card ∧ Safe G X :=
    fun ⟨X,hSize,hSafe⟩ => by have := c.no14 X hSafe; omega
  apply eight_mixed_private_slots_impossible hC8 hC huC hDom
    (fun x hx => (mem_filter.mp hx).2.1) (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x) hCover
  intro a ha
  apply private_fiber_mixed_slots c.fourFree (hClique a ha) ?_ ?_ ?_
  · intro v hv w hw
    exact low_holder_seen hC hCL hC8 ha hv hw (hMeet v (mem_filter.mp hv).1)
  · intro x hx y hy hxy hn
    let T : Finset (Fin 67) := {x,y}
    have hT : T ⊆ fiber G C H a := insert_subset hx (singleton_subset_iff.mpr hy)
    have hT2 : T.card = 2 := card_pair hxy
    have hTI : G.IsIndepSet T := by
      intro s hs t ht hst
      change s ∈ ({x,y} : Finset (Fin 67)) at hs
      change t ∈ ({x,y} : Finset (Fin 67)) at ht
      simp only [mem_insert,mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (hst rfl).elim
      · exact hn
      · exact fun h => hn h.symm
      · exact (hst rfl).elim
    let J := C.erase a ∪ T
    obtain ⟨hJ,hnJ,hJH,hJC⟩ := private_high_fiber_replacement hC hDis hC8 ha hT hTI
    change J.card = 7 + T.card at hnJ
    change J ∩ H = T at hJH
    have hn : J.card = 9 := by omega
    obtain ⟨K,hChain,hK6,hPure⟩ := rank_eleven_three_eights_near_nine_successor
      c hH hAlpha hThree hu hJ hn (by rw [hJH,hT2]) (hRetReplace a ha J hJC)
    have hKeepH := (enlargement_chain_of_full_high_gain (H := H) hChain
      (by rw [hJH,hT2,hK6])).1
    have hTkeep (v : Fin 67) (hv : v ∈ T) : v ∈ K ∩ H :=
      mem_inter.mpr ⟨hKeepH (hJH.symm ▸ hv),(mem_filter.mp (hT hv)).1⟩
    exact ⟨hPure x (hTkeep x (by simp [T])) a (fiber_contact hx).2,
      hPure y (hTkeep y (by simp [T])) a (fiber_contact hy).2⟩
  · intro T hT hT3 hTI
    let J := C.erase a ∪ T
    obtain ⟨hJ,hnJ,hJH,hJC⟩ := private_high_fiber_replacement hC hDis hC8 ha hT hTI
    change J.card = 7 + T.card at hnJ
    change J ∩ H = T at hJH
    have hn : J.card = 10 := by omega
    have hr : 6 ≤ bareContacts G (J \ H) u := (by decide : 6 ≤ 7).trans (hRetReplace a ha J hJC)
    obtain ⟨K,_,hChain,hK6,_⟩ := rank_eleven_three_eights_near_ten_successor
      c hH hAlpha hThree hu hJ hn (by rw [hJH,hT3]; decide) hr
    have hh := enlargement_chain_high_count (H := H) hChain
    rw [hJH,hT3,hK6] at hh
    omega

#print axioms rank_eleven_three_eights_impossible
end Erdos151.Order67
