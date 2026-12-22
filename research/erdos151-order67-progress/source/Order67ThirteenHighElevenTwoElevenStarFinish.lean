import Order67ThirteenHighElevenTwoElevenStarNear
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon
import Order67NormalForm

/-! The full star leaves too few private vertices at its seven low anchors and its centre. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts fiber fiber_contact fiber_private oneContact sum_fiber_sizes fiber_card_le_two)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_full_star_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp1 : spokes G H p = 1) : False := by
  let U := isolates G H
  obtain ⟨hStar,_,_,s,hs,hs7,hps⟩ := rank_eleven_two_eights_grade_eleven_full_star c hH hAlpha hTwo hp hp11 hp1
  let L := lows H
  let C := L.filter (Bare G s)
  let A := insert p C
  have hsH := (mem_sdiff.mp hs).1
  have hC7 : C.card = 7 := hs7
  have hC : G.IsIndepSet C := bareNeighbors_independent G L s
  have hpC : p ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hp
  have hA : G.IsIndepSet A := indep_insert_of_misses hC fun x hx hpx =>
    hps.2 ⟨x,hpx.symm,(mem_filter.mp hx).2.1.symm⟩
  have hA8 : A.card = 8 := by rw [card_insert_of_notMem hpC,hC7]
  have hAH : A ∩ H = {p} := by
    ext x
    simp only [A,mem_inter,mem_insert,mem_singleton]
    refine ⟨?_,fun h => ⟨Or.inl h,h.symm ▸ hp⟩⟩
    rintro ⟨rfl | hx,hxH⟩
    · rfl
    · exact ((mem_sdiff.mp (mem_filter.mp hx).1).2 hxH).elim
  have hCountRet (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) s := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨hxL,hsx⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hsx⟩
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hn
    have hJ := indep_insert_of_misses hA hn
    have hnJ : (insert x A).card = 9 := by rw [card_insert_of_notMem hx,hA8]
    have hSub : (insert x A) ∩ H ⊆ {x,p} := by
      intro y hy
      obtain ⟨hyA,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyA with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (hAH ▸ mem_inter.mpr ⟨h,hyH⟩)
    have ht : ((insert x A) ∩ H).card ≤ 2 := by
      have hh := (card_le_card hSub).trans (card_insert_le x ({p} : Finset (Fin 67)))
      simpa using hh
    have hKeep : C ⊆ C ∩ insert x A := fun y hy => mem_inter.mpr ⟨hy,mem_insert_of_mem (mem_insert_of_mem hy)⟩
    have hCkeep := (card_le_card hKeep).trans (hCountRet (insert x A))
    exact rank_eleven_two_eights_full_star_near_nine_impossible (s := s) c hH hAlpha hTwo hp hp11 hp1
      hJ hnJ ht (by omega)
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y)
      (hCase : a = p ∨ (x ∉ H ∧ y ∉ H)) : G.Adj x y := by
    by_contra hn
    let J := insert x (insert y (A.erase a))
    have hErase : G.IsIndepSet (A.erase a : Set (Fin 67)) :=
      fun _ hu _ hv => hA (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    have hY := indep_insert_of_misses hErase (fun v hv => hy.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hn
      · exact hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hnJ : J.card = 9 := by
      dsimp [J]
      rw [card_insert_of_notMem (by simp [hxy,hx.1]),card_insert_of_notMem (fun h => hy.1 (mem_of_mem_erase h)),
        card_erase_of_mem ha,hA8]
    have hKeep : C.erase a ⊆ C ∩ J := by
      intro v hv
      obtain ⟨hne,hvC⟩ := mem_erase.mp hv
      exact mem_inter.mpr ⟨hvC,mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hne,mem_insert_of_mem hvC⟩))⟩
    have hr := (card_le_card hKeep).trans (hCountRet J)
    have hLow : 6 ≤ bareContacts G (J \ H) s := by
      by_cases he : a ∈ C
      · rw [card_erase_of_mem he,hC7] at hr
        exact hr
      · rw [erase_eq_of_notMem he,hC7] at hr
        omega
    have ht : (J ∩ H).card ≤ 2 := by
      rcases hCase with h | ⟨hxH,hyH⟩
      · subst a
        have hSub : J ∩ H ⊆ {x,y} := by
          intro v hv
          obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert.mpr (Or.inl h)
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert_of_mem (mem_singleton.mpr h)
          have hm : v ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hvJ,hvH⟩
          exact ((mem_erase.mp hvJ).1 (mem_singleton.mp (hAH ▸ hm))).elim
        have hh := card_le_card hSub
        rwa [card_pair hxy] at hh
      · have hSub : J ∩ H ⊆ ({p} : Finset (Fin 67)) := by
          intro v hv
          obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact (hxH (h ▸ hvH)).elim
          rcases mem_insert.mp hvJ with h | hvJ
          · exact (hyH (h ▸ hvH)).elim
          exact hAH ▸ mem_inter.mpr ⟨mem_of_mem_erase hvJ,hvH⟩
        have hh := card_le_card hSub
        rw [card_singleton] at hh
        omega
    exact rank_eleven_two_eights_full_star_near_nine_impossible (s := s) c hH hAlpha hTwo hp hp11 hp1 hJ hnJ ht hLow
  let W := univ \ A
  have hpIn : p ∈ A := mem_insert_self _ _
  have hOut (X : Finset (Fin 67)) (hX : X ⊆ W) (a x : Fin 67) (hx : x ∈ fiber G A X a) : x ∉ A :=
    (mem_sdiff.mp (hX (mem_filter.mp hx).1)).2
  have hPCap : (fiber G A W p).card ≤ 2 := by
    apply fiber_card_le_two c.fourFree
    intro x hx y hy hxy
    exact hPair p hpIn x y (fiber_private hx (hOut W Subset.rfl p x hx))
      (fiber_private hy (hOut W Subset.rfl p y hy)) hxy (Or.inl rfl)
  let WL := L \ A
  have hWL : WL ⊆ W := fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have hCL (a : Fin 67) (ha : a ∈ C) : (fiber G A WL a).card ≤ 2 := by
    apply fiber_card_le_two c.fourFree
    intro x hx y hy hxy
    have hxL : x ∈ L := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hyL : y ∈ L := (mem_sdiff.mp (mem_filter.mp hy).1).1
    exact hPair a (mem_insert_of_mem ha) x y (fiber_private hx (hOut WL hWL a x hx))
      (fiber_private hy (hOut WL hWL a y hy)) hxy (Or.inr ⟨(mem_sdiff.mp hxL).2,(mem_sdiff.mp hyL).2⟩)
  have hCover (a : Fin 67) (ha : a ∈ C) :
      fiber G A W a ⊆ fiber G A WL a ∪ fiber G A U a := by
    intro x hx
    obtain ⟨hxW,hRow⟩ := mem_filter.mp hx
    have hxA : x ∉ A := (mem_sdiff.mp hxW).2
    by_cases hxH : x ∈ H
    · have hxU : x ∈ U := by
        by_contra hxU
        have hxp : x ≠ p := fun h => hxA (h.symm ▸ hpIn)
        have hxS : x ∈ H \ insert p U := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxU⟩
        have hpx := (mem_filter.mp (show x ∈ H.filter (Bare G p) from hStar.symm ▸ hxS)).2
        exact (fiber_private hx hxA).2.2 p hpIn (fun h => hpC (h.symm ▸ ha)) hpx.1.symm
      exact mem_union_right _ (mem_filter.mpr ⟨hxU,hRow⟩)
    · have hxWL : x ∈ WL := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hxA⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hxWL,hRow⟩)
  have hSum (a : Fin 67) (ha : a ∈ C) :
      (fiber G A W a).card ≤ 2 + (fiber G A U a).card := by
    have hh := (card_le_card (hCover a ha)).trans (card_union_le _ _)
    have := hCL a ha
    omega
  have hUU := sum_le_sum_of_subset_of_nonneg (f := fun a => (fiber G A U a).card)
    (subset_insert p C) (fun _ _ _ => Nat.zero_le _)
  rw [sum_fiber_sizes] at hUU
  change (∑ a ∈ C, (fiber G A U a).card) ≤ (oneContact G A U).card at hUU
  have hU2 : (oneContact G A U).card ≤ 2 := (card_le_card (filter_subset _ _)).trans_eq hTwo
  have hBig := sum_le_sum hSum
  rw [sum_add_distrib,sum_const,smul_eq_mul,hC7] at hBig
  have hAcount := sum_fiber_sizes G A W
  change (∑ a ∈ insert p C, (fiber G A W a).card) = _ at hAcount
  rw [sum_insert hpC] at hAcount
  have hPriv : (oneContact G A W).card ≤ 18 := by omega
  have hNoSafe : ¬ ∃ X : Finset (Fin 67), 14 ≤ X.card ∧ Safe G X :=
    fun ⟨X,hSize,hSafe⟩ => by have := c.no14 X hSafe; omega
  have hDeg (v : Fin 67) : G.degree v ≤ 13 := degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe v
  have hpDeg : G.degree p = 11 := by
    have he : G.neighborFinset p = ManyHigh.bareRow G p := by
      ext x
      simp only [mem_neighborFinset,ManyHigh.bareRow,mem_filter,mem_univ,true_and]
      exact ⟨rank_eleven_grade_eleven_pure hAlpha hp11 x,fun h => h.1⟩
    rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card p,hp11]
  have hDegSum := sum_le_sum (s := C) (g := fun _ => 13) (fun x _ => hDeg x)
  rw [sum_const,smul_eq_mul,hC7] at hDegSum
  have hsA : s ∉ A := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hps.1.ne h.symm
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 hsH
  have hCenter (x : Fin 67) (hx : x ∈ A) : G.Adj s x := by
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ hps.1.symm
    · exact (mem_filter.mp h).2.1
  have hContacts : ordinaryContacts G A s = 8 := by
    change (A.filter (G.Adj s)).card = 8
    rw [filter_eq_self.mpr hCenter,hA8]
  have hEx := single_le_sum (s := W) (f := fun v => ordinaryContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A W).card =
    2 * (67 - A.card) + ∑ v ∈ W, (ordinaryContacts G A v - 2) at hLedger
  have hAdeg : (∑ x ∈ A, G.degree x) = G.degree p + ∑ x ∈ C, G.degree x := sum_insert hpC
  omega

#print axioms rank_eleven_two_eights_grade_eleven_full_star_impossible
end Erdos151.Order67
