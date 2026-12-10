import Order67PEmptySixIsolatedHolderSlots

/-! A near-spoke saturation and purity condition gives the ordinary private-holder contradiction. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn ordinaryContacts fiber fiber_private fiber_contact fiber_card_le_two
  low_holder_seen induced_local_of_no_enlargement oneContact sum_fiber_sizes four_clique_absurd)
open ElevenHighThirteen (lows spokes)

open Classical in
theorem noP_near_holder_capacity_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hNear : ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → 9 ≤ I.card →
      (I ∩ H).card + 16 ≤ 2 * I.card → 16 ≤ I.card + bareContacts G (I \ H) u →
      (I ∩ H).card + 16 = 2 * I.card ∧ ∀ x ∈ I ∩ H, ∀ y ∉ H, G.Adj x y → Bare G x y) :
    False := by
  let C := (lows H).filter (Bare G u)
  let W := lows H \ C
  let F := fiber G C H
  let P := fiber G C W
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  have hRetention (I : Finset (Fin 67)) : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,(mem_sdiff.mp (hCL hxC)).2⟩,(mem_filter.mp hxC).2⟩
  have hNoLow : ¬ enlargesIn G C (lows H) := by
    rintro ⟨J,hJL,hJ,hSize,hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := AtMostFiveHigh.low_inter_empty hJL
    have hSat := (hNear hJ (by omega) (by rw [hEmpty,card_empty]; omega) (by have := hRetention J; omega)).1
    rw [hEmpty,card_empty] at hSat
    omega
  have hMeet (x : Fin 67) (hxH : x ∈ H) (J : Finset (Fin 67)) (hJL : J ⊆ lows H)
      (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hRet : 7 ≤ (C ∩ J).card) :
      0 < ordinaryContacts G J x := by
    by_contra! hn
    have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hxH
    have hMiss (y : Fin 67) (hy : y ∈ J) : ¬ G.Adj x y := fun he => by
      have hp : 0 < ordinaryContacts G J x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩
      omega
    have hInd := indep_insert_of_misses hJ hMiss
    have hSize : (insert x J).card = 9 := by rw [card_insert_of_notMem hxJ,hJ8]
    have hWidth : ((insert x J) ∩ H).card ≤ 1 := by
      have hEmpty := AtMostFiveHigh.low_inter_empty hJL
      simp [hxH,hEmpty]
    have hMono : (C ∩ J).card ≤ (C ∩ insert x J).card :=
      card_le_card (inter_subset_inter Subset.rfl (subset_insert x J))
    have hSat := (hNear hInd (by omega) (by omega) (by have := hRetention (insert x J); omega)).1
    omega
  have hLift (a : Fin 67) (ha : a ∈ C) (T : Finset (Fin 67))
      (hTF : T ⊆ F a) (hTI : G.IsIndepSet T) (hT : 2 ≤ T.card) :
      T.card = 2 ∧ ∀ x ∈ T, ∀ y ∉ H, G.Adj x y → Bare G x y := by
    let I := C.erase a ∪ T
    have hTH : T ⊆ H := hTF.trans (filter_subset _ _)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 (hTH hy)
    have hPriv (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) : ¬ G.Adj x y := by
      have hxOut : x ∉ C := fun hh => (mem_sdiff.mp (hCL hh)).2 (hTH hx)
      exact (fiber_private (hTF hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => hPriv y hy x hx h.symm
      · exact hPriv x hx y hy
      · exact hTI hx hy hne
    have hSize : I.card = 7 + T.card := by
      change (C.erase a ∪ T).card = _
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8]
    have hEq : I ∩ H = T := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
        rcases mem_union.mp hxI with hx | hx
        · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
        · exact hx
      · exact fun x hx => mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
    have hKeep := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
    rw [card_erase_of_mem ha,hC8] at hKeep
    obtain ⟨hSat,hPure⟩ := hNear hI (by omega)
      (by rw [hEq,hSize]; omega) (by have := hRetention I; omega)
    rw [hEq] at hSat hPure
    exact ⟨by omega,hPure⟩
  obtain ⟨hDomLow,hLowClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hCross (a : Fin 67) (ha : a ∈ C) (x : Fin 67) (hx : x ∈ F a)
      (y : Fin 67) (hy : y ∈ P a) : G.Adj x y :=
    low_holder_seen hC hCL hC8 ha hx hy (hMeet x (mem_filter.mp hx).1)
  have hSlots (a : Fin 67) (ha : a ∈ C) : (P a).card + (F a).card ≤ 2 := by
    have hP2 : (P a).card ≤ 2 := fiber_card_le_two hG (hLowClique a ha)
    have hPair (x y : Fin 67) (hx : x ∈ F a) (hy : y ∈ F a) (hne : x ≠ y)
        (hxy : ¬ G.Adj x y) : (F a).card ≤ 2 ∧ (P a).card = 0 := by
      let T : Finset (Fin 67) := {x,y}
      have ht : T.card = 2 := card_pair hne
      have hTF : T ⊆ F a := insert_subset hx (singleton_subset_iff.mpr hy)
      have hTI : G.IsIndepSet T := indep_insert_of_misses
        (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
        (fun z hz => by rw [mem_singleton.mp hz]; exact hxy)
      obtain ⟨_,hPure⟩ := hLift a ha T hTF hTI (by omega)
      have hxT : x ∈ T := by simp [T]
      have hyT : y ∈ T := by simp [T]
      have haN : a ∉ H := (mem_sdiff.mp (hCL ha)).2
      have haX := hPure x hxT a haN (fiber_contact hx).2
      have haY := hPure y hyT a haN (fiber_contact hy).2
      have hFsub : F a ⊆ T := by
        intro z hz
        by_contra hzT
        have hzX : ¬ G.Adj z x := fun h => haX.2 ⟨z,h,(fiber_contact hz).2⟩
        have hzY : ¬ G.Adj z y := fun h => haY.2 ⟨z,h,(fiber_contact hz).2⟩
        have hInd : G.IsIndepSet ((insert z T : Finset (Fin 67)) : Set (Fin 67)) := indep_insert_of_misses hTI (by
          intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact hzX
          · rwa [mem_singleton.mp hq])
        have h3 : (insert z T).card = 3 := by rw [card_insert_of_notMem hzT,ht]
        have hh := (hLift a ha (insert z T) (insert_subset hz hTF) hInd (by omega)).1
        omega
      have hP0 : (P a).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact haX.2 ⟨z,(hCross a ha x hx z hz).symm,(fiber_contact hz).2⟩
      exact ⟨(card_le_card hFsub).trans ht.le,hP0⟩
    by_cases hHighClique : G.IsClique (F a : Set (Fin 67))
    swap
    · unfold SimpleGraph.IsClique Set.Pairwise at hHighClique
      push Not at hHighClique
      obtain ⟨x,hx,y,hy,hne,hxy⟩ := hHighClique
      obtain ⟨hf,hp⟩ := hPair x y hx hy hne hxy
      omega
    have hF2 : (F a).card ≤ 2 := fiber_card_le_two hG hHighClique
    by_contra! hb
    have hBoth (A B : Finset (Fin 67))
        (ha2 : A.card = 2) (hb1 : 0 < B.card)
        (hA : ∀ x ∈ A, G.Adj x a) (hB : ∀ x ∈ B, G.Adj x a)
        (hAC : G.IsClique (A : Set (Fin 67)))
        (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : False := by
      obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp ha2
      have hx : x ∈ A := hEq.symm ▸ (by simp : x ∈ ({x,y} : Finset (Fin 67)))
      have hy : y ∈ A := hEq.symm ▸ (by simp : y ∈ ({x,y} : Finset (Fin 67)))
      obtain ⟨z,hz⟩ := card_pos.mp hb1
      exact four_clique_absurd hG (hA x hx).symm (hA y hy).symm (hAC hx hy hxy)
        (hB z hz) (hAB x hx z hz).symm (hAB y hy z hz).symm
    by_cases hP : (P a).card = 2
    · exact hBoth (P a) (F a) hP (by omega) (fun _ hx => (fiber_contact hx).2)
        (fun _ hx => (fiber_contact hx).2) (hLowClique a ha)
        (fun x hx y hy => (hCross a ha y hy x hx).symm)
    · exact hBoth (F a) (P a) (by omega) (by omega) (fun _ hx => (fiber_contact hx).2)
        (fun _ hx => (fiber_contact hx).2) hHighClique (hCross a ha)
  have hCenter : ∀ x ∈ C, G.Adj u x := fun x hx => (mem_filter.mp hx).2.1
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hDom (x : Fin 67) (hx : x ∉ C) : ∃ a ∈ C, G.Adj x a := by
    have hp : 0 < ordinaryContacts G C x := by
      by_cases hxH : x ∈ H
      · exact hMeet x hxH C hCL hC hC8 (by rw [inter_self,hC8]; decide)
      · exact hDomLow x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hx⟩)
    obtain ⟨a,ha⟩ := card_pos.mp hp
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hSize,hSafe⟩ => by have := hNo14 S hSafe; omega
  have hPrivate := dominating_eight_private_holders hC8 hC huC hDom hCenter
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen hG hNoSafe x)
  have hCover : oneContact G C (univ \ C) ⊆ oneContact G C W ∪ oneContact G C H := by
    intro x hx
    obtain ⟨hxOut,hxOne⟩ := mem_filter.mp hx
    by_cases hxH : x ∈ H
    · exact mem_union_right _ (mem_filter.mpr ⟨hxH,hxOne⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,(mem_sdiff.mp hxOut).2⟩,hxOne⟩)
  change 20 ≤ (oneContact G C (univ \ C)).card at hPrivate
  have hTotal := hPrivate.trans ((card_le_card hCover).trans (card_union_le _ _))
  rw [← sum_fiber_sizes,← sum_fiber_sizes] at hTotal
  have hCap := sum_le_sum hSlots
  rw [sum_add_distrib,sum_const,smul_eq_mul,hC8] at hCap
  change 20 ≤ (∑ a ∈ C, (P a).card) + ∑ a ∈ C, (F a).card at hTotal
  omega


#print axioms noP_near_holder_capacity_impossible
end Erdos151.Order67.ThirteenHighThirteen
