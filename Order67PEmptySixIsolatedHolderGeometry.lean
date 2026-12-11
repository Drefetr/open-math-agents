import Order67PEmptySixIsolatedNearPurity

/-! Independent holder sets around a low eight-spoke neighborhood. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn ordinaryContacts fiber fiber_private fiber_contact fiber_card_le_two)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_holder_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    (¬ enlargesIn G C (lows H)) ∧
    (∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v) ∧
    (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) ∧
    (∀ a ∈ C, ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → PureAt G v ∨ PureAt G w) := by
  intro C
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
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨J,hJL,hJ,hSize,hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := AtMostFiveHigh.low_inter_empty hJL
    obtain ⟨K,_,_,_,h12,h8,_,hWidth,_,_,_,_⟩ :=
      noP_six_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hGrade
        hu hu8 hJ (by omega) (by rw [hEmpty,card_empty]; omega) (by have := hRetention J; omega)
    rw [hEmpty,card_empty] at hWidth
    omega
  · intro v hv J hJL hJ hJ8 hKeep
    have hR : 7 ≤ bareContacts G J u := by
      have hEq : J \ H = J := sdiff_eq_left.mpr
        (disjoint_left.mpr fun x hx hxH => (mem_sdiff.mp (hJL hx)).2 hxH)
      have h := hRetention J
      rw [hEq] at h
      exact hKeep.trans h
    obtain ⟨x,hx,hvx⟩ := noP_six_isolated_low_eight_meets_high hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hIso hGrade hu hu8 hv hJ hJ8 (fun x hx => (mem_sdiff.mp (hJL hx)).2) hR
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
  · intro a ha T hT hT3 hTI
    let I := C.erase a ∪ T
    have hTH : T ⊆ H := hT.trans (filter_subset _ _)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 (hTH hy)
    have hPriv (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) : ¬ G.Adj x y := by
      have hxOut : x ∉ C := fun hh => (mem_sdiff.mp (hCL hh)).2 (hTH hx)
      exact (fiber_private (hT hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => hPriv y hy x hx h.symm
      · exact hPriv x hx y hy
      · exact hTI hx hy hne
    have hSize : I.card = 10 := by
      change (C.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8,hT3]
    have hWidth : (I ∩ H).card ≤ 3 := by
      rw [← hT3]
      apply card_le_card
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hx | hx
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
      · exact hx
    have hKeep := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
    rw [card_erase_of_mem ha,hC8] at hKeep
    obtain ⟨J,_,_,_,h12,h8,_,hGain,_,_,_,_⟩ :=
      noP_six_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hGrade
        hu hu8 hI (by omega) (by omega) (by have := hRetention I; omega)
    omega
  · intro a ha v hv w hw hvw hNot
    let T : Finset (Fin 67) := {v,w}
    let I := C.erase a ∪ T
    have hTF : T ⊆ fiber G C H a := insert_subset hv (singleton_subset_iff.mpr hw)
    have hTH : T ⊆ H := hTF.trans (filter_subset _ _)
    have hTI : G.IsIndepSet T := indep_insert_of_misses
      (by simp : G.IsIndepSet ({w} : Finset (Fin 67))) (fun y hy => by rw [mem_singleton.mp hy]; exact hNot)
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
    have hSize : I.card = 9 := by
      change (C.erase a ∪ T).card = 9
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8,show T.card = 2 from card_pair hvw]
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
    have hImpure := noP_six_isolated_near_nine_at_most_one_impure hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hIso hGrade hu hu8 hI hSize (by rw [hEq]; exact (card_pair hvw).le)
      (by have := hRetention I; omega)
    by_contra! hn
    have hBad (x : Fin 67) (hx : ¬ PureAt G x) : ∃ y, G.Adj x y ∧ ¬ Bare G x y := by
      unfold PureAt at hx
      push Not at hx
      obtain ⟨y,hy,hb⟩ := hx
      exact ⟨y,hy,hb⟩
    have hSub : T ⊆ (I ∩ H).filter (fun x => ∃ y, G.Adj x y ∧ ¬ Bare G x y) := by
      intro x hx
      refine mem_filter.mpr ⟨hEq.symm ▸ hx,?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact hBad _ hn.1
      · obtain rfl := mem_singleton.mp hx
        exact hBad _ hn.2
    exact (by decide : ¬ (2 ≤ (1 : ℕ))) ((card_pair hvw).symm ▸ (card_le_card hSub).trans hImpure)

#print axioms noP_six_isolated_holder_geometry


open Classical in
theorem holder_fibre_of_good_anchor_contact
    {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (good : Fin 67 → Prop)
    (hGood : ∀ x ∈ fiber G C H a, good x → Bare G x a)
    (hNoTriple : ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False)
    (hPair : ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → good v ∨ good w) :
    let F := fiber G C H a
    F.card ≤ 3 ∧ (F.card = 3 →
      ∃ p ∈ F, good p ∧ G.IsClique (F.erase p : Set (Fin 67))) := by
  intro F
  by_cases hSmall : F.card ≤ 2
  · exact ⟨by omega,fun h => False.elim (by omega)⟩
  have hNotClique : ¬ G.IsClique (F : Set (Fin 67)) := fun hh =>
    hSmall (fiber_card_le_two hG hh)
  have hMiss : ∃ v ∈ F, ∃ w ∈ F, v ≠ w ∧ ¬ G.Adj v w := by
    by_contra! h
    apply hNotClique
    intro v hv w hw hne
    exact h v hv w hw hne
  obtain ⟨v,hv,w,hw,hvw,hn⟩ := hMiss
  have hPure : ∃ p ∈ F, good p := by
    rcases hPair v hv w hw hvw hn with hp | hp
    · exact ⟨v,hv,hp⟩
    · exact ⟨w,hw,hp⟩
  obtain ⟨p,hp,hpPure⟩ := hPure
  have hpMiss (x : Fin 67) (hx : x ∈ F) : ¬ G.Adj p x := fun h =>
    (hGood p hp hpPure).2 ⟨x,h.symm,(fiber_contact hx).2⟩
  have hClique : G.IsClique (F.erase p : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    have hxF := (mem_erase.mp hx).2
    have hyF := (mem_erase.mp hy).2
    let T : Finset (Fin 67) := {x,y}
    have hT : T ⊆ F := insert_subset hxF (singleton_subset_iff.mpr hyF)
    have hInd : G.IsIndepSet T := indep_insert_of_misses
      (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
      (fun z hz => by rw [mem_singleton.mp hz]; exact hNot)
    have hInd' : G.IsIndepSet (insert p T : Finset (Fin 67)) :=
      indep_insert_of_misses hInd fun z hz => hpMiss z (hT hz)
    have hNot : p ∉ T := by
      simp [T,(mem_erase.mp hx).1.symm,(mem_erase.mp hy).1.symm]
    have hSize : (insert p T).card = 3 := by rw [card_insert_of_notMem hNot,card_pair hxy]
    exact hNoTriple _ (insert_subset hp hT) hSize hInd'
  have hRest : (F.erase p).card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T,hT,hT3⟩ := exists_subset_card_eq (show 3 ≤ (F.erase p).card by omega)
    have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hT),hT3⟩
    exact hG _ (hTri.insert (a := a) fun x hx => (fiber_contact (mem_of_mem_erase (hT hx))).2.symm)
  rw [card_erase_of_mem hp] at hRest
  exact ⟨by omega,fun _ => ⟨p,hp,hpPure,hClique⟩⟩

open Classical in
theorem six_isolated_high_holder_fibre
    {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4)
    (hNoTriple : ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False)
    (hPair : ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → PureAt G v ∨ PureAt G w) :
    let F := fiber G C H a
    F.card ≤ 3 ∧ (F.card = 3 →
      ∃ p ∈ F, PureAt G p ∧ G.IsClique (F.erase p : Set (Fin 67))) :=
  holder_fibre_of_good_anchor_contact hG (PureAt G)
    (fun x hx h => h a (fiber_contact hx).2) hNoTriple hPair

#print axioms holder_fibre_of_good_anchor_contact
#print axioms six_isolated_high_holder_fibre
end Erdos151.Order67.ThirteenHighThirteen
