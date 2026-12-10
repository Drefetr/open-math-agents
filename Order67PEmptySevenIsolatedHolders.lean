import Order67PEmptySevenIsolatedNear
import Order67TwelveHighUpperPrivateHolders

/-! Restrictions on private holders of an isolated eight-spoke row. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open AtMostFiveHigh (fiber fiber_private ordinaryContacts)

open Classical in
theorem noP_seven_isolated_row_holder_constraints
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    (∀ v ∈ H, ∀ I ⊆ lows H, G.IsIndepSet I → I.card = 8 →
      7 ≤ (C ∩ I).card → 0 < ordinaryContacts G I v) ∧
    (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) ∧
    (∀ a ∈ C, ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C H a,
      x ≠ y → ¬ Bare G x a → ¬ Bare G y a → G.Adj x y) := by
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCI : G.IsIndepSet C := by
    intro x hx y hy _ hxy
    exact (mem_filter.mp hx).2.2 ⟨y,(mem_filter.mp hy).2.1.symm,hxy.symm⟩
  have hRet (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxL,hux⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hux⟩
  have hNear (I : Finset (Fin 67)) := noP_seven_isolated_near_terminal (I := I) hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hIso hu hu8
  have hMeet (v : Fin 67) (hv : v ∈ H) (I : Finset (Fin 67)) (hIL : I ⊆ lows H)
      (hI : G.IsIndepSet I) (hI8 : I.card = 8) (hKeep : 7 ≤ (C ∩ I).card) :
      0 < ordinaryContacts G I v := by
    by_contra! h
    have hMiss (x : Fin 67) (hx : x ∈ I) : ¬ G.Adj v x := by
      intro hvx
      have hp : 0 < ordinaryContacts G I v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
      omega
    let A := insert v I
    have hvI : v ∉ I := fun hx => (mem_sdiff.mp (hIL hx)).2 hv
    have hAI : G.IsIndepSet A := indep_insert_of_misses hI hMiss
    have hA9 : A.card = 9 := by change (insert v I).card = 9; rw [card_insert_of_notMem hvI,hI8]
    have hAS : A ∩ H ⊆ ({v} : Finset (Fin 67)) := by
      intro x hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxI
      · exact mem_singleton_self _
      · exact False.elim ((mem_sdiff.mp (hIL hxI)).2 hxH)
    have hA1 : (A ∩ H).card ≤ 1 := by simpa using card_le_card hAS
    have hCA : C ∩ I ⊆ C ∩ A := by
      intro x hx
      obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hxC,mem_insert_of_mem hxI⟩
    have hAkeep : 7 ≤ bareContacts G (A \ H) u :=
      hKeep.trans ((card_le_card hCA).trans (hRet A))
    obtain ⟨J,m,_,hChain,hJ12,hJ8,_,_⟩ := hNear A hAI (by omega) (by omega) (by omega)
    have hSize := (enlargement_chain_bounds hChain).1
    have hGain := enlargement_chain_high_count (H := H) hChain
    omega
  have hSwap (a : Fin 67) (ha : a ∈ C) (T : Finset (Fin 67))
      (hT : T ⊆ fiber G C H a) (hTI : G.IsIndepSet T) :
      let I := C.erase a ∪ T
      G.IsIndepSet I ∧ I.card = 7 + T.card ∧ I ∩ H = T ∧
        7 ≤ bareContacts G (I \ H) u := by
    let I := C.erase a ∪ T
    have hTH : T ⊆ H := fun x hx => (mem_filter.mp (hT hx)).1
    have hOut (x : Fin 67) (hx : x ∈ T) : x ∉ C :=
      fun hxC => (mem_sdiff.mp (hCL hxC)).2 (hTH hx)
    have hCross (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) :
        ¬ G.Adj x y :=
      (fiber_private (hT hx) (hOut x hx)).2.2 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
    have hDis : Disjoint (C.erase a) T :=
      disjoint_left.mpr fun x hx hxT => hOut x hxT (mem_erase.mp hx).2
    have hErase : (C.erase a).card = 7 := by rw [card_erase_of_mem ha,hC8]
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy hxy hadj
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hCI (mem_erase.mp hx).2 (mem_erase.mp hy).2 hxy hadj
      · exact hCross y hy x hx hadj.symm
      · exact hCross x hx y hy hadj
      · exact hTI hx hy hxy hadj
    · change (C.erase a ∪ T).card = _
      rw [card_union_of_disjoint hDis,hErase]
    · ext x
      constructor
      · intro hx
        obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
        exact (mem_union.mp hxI).elim
          (fun h => False.elim ((mem_sdiff.mp (hCL (mem_erase.mp h).2)).2 hxH)) id
      · intro hx
        exact mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
    · have hs : C.erase a ⊆ C ∩ I :=
        fun x hx => mem_inter.mpr ⟨(mem_erase.mp hx).2,mem_union_left _ hx⟩
      have hc := (card_le_card hs).trans (hRet I)
      change 7 ≤ bareContacts G (I \ H) u
      omega
  change _ ∧ _ ∧ _
  refine ⟨hMeet,?_,?_⟩
  · intro a ha T hT hT3 hTI
    obtain ⟨hI,hN,hW,hR⟩ := hSwap a ha T hT hTI
    rw [hT3] at hN
    obtain ⟨J,m,_,hChain,hJ12,hJ8,_,_⟩ := hNear _ hI (by omega)
      (by rw [hW,hT3]; omega) (by omega)
    have hSize := (enlargement_chain_bounds hChain).1
    have hGain := enlargement_chain_high_count (H := H) hChain
    rw [hW,hT3] at hGain
    omega
  · intro a ha x hx y hy hxy hxb hyb
    by_contra hn
    let T : Finset (Fin 67) := {x,y}
    have hT : T ⊆ fiber G C H a := by
      intro z hz
      rcases mem_insert.mp hz with rfl | he
      · exact hx
      · obtain rfl := mem_singleton.mp he
        exact hy
    have hTI : G.IsIndepSet T := by
      exact indep_insert_of_misses (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
        (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
    have hT2 : T.card = 2 := card_pair hxy
    obtain ⟨hI,hN,hW,hR⟩ := hSwap a ha T hT hTI
    rw [hT2] at hN
    obtain ⟨J,m,_,hChain,hJ12,hJ8,hJU,hRaw⟩ := hNear _ hI (by omega)
      (by rw [hW,hT2]; omega) (by omega)
    have hSize := (enlargement_chain_bounds hChain).1
    have hGain := enlargement_chain_high_count (H := H) hChain
    rw [hW,hT2] at hGain
    have hTJ : T ⊆ J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    exact noP_seven_isolated_near_terminal_no_two_impure hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hIso hJ12 hJ8 hJU hRaw
      (mem_inter.mpr ⟨hTJ (by simp [T]),(mem_filter.mp hx).1⟩)
      (mem_inter.mpr ⟨hTJ (by simp [T]),(mem_filter.mp hy).1⟩)
      hxy (fun hp => hxb (hp a (AtMostFiveHigh.fiber_contact hx).2))
      (fun hp => hyb (hp a (AtMostFiveHigh.fiber_contact hy).2))

#print axioms noP_seven_isolated_row_holder_constraints

end Erdos151.Order67.ThirteenHighThirteen
