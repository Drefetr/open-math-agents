import Order67PEmptySixIsolatedHolderGeometry
import Order67PEmptySixIsolatedHolderArithmetic

/-! The low-private and high-holder fibers attain their tight sizes. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact fiber_card_le_two low_holder_seen ordinaryContacts
  oneContact sum_fiber_sizes induced_local_of_no_enlargement four_clique_absurd)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem six_isolated_holder_slot_bound
    {G : SimpleGraph (Fin 67)} {H C L : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4)
    (hClique : G.IsClique (fiber G C L a : Set (Fin 67)))
    (hCross : ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C L a, G.Adj x y)
    (hPair : ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → Bare G v a ∨ Bare G w a)
    (hF3 : (fiber G C H a).card ≤ 3) :
    let P := fiber G C L a
    let F := fiber G C H a
    P.card + F.card ≤ 2 + (if F.card = 3 then 1 else 0) := by
  intro P F
  have hP2 : P.card ≤ 2 := fiber_card_le_two hG hClique
  by_cases hPFull : P.card = 2
  · have hF0 : F.card = 0 := by
      by_contra! hPos
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < F.card by omega)
      obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hPFull
      have hx : x ∈ P := hEq.symm ▸ (by simp : x ∈ ({x,y} : Finset (Fin 67)))
      have hy : y ∈ P := hEq.symm ▸ (by simp : y ∈ ({x,y} : Finset (Fin 67)))
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hClique hx hy hxy) (fiber_contact hv).2 (hCross v hv x hx) (hCross v hv y hy)
    omega
  by_cases hPOne : P.card = 1
  · have hF1 : F.card ≤ 1 := by
      by_contra! hBig
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
      obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp hBig
      have hNo : ¬ G.Adj v w := fun h =>
        four_clique_absurd hG (fiber_contact hv).2.symm (fiber_contact hw).2.symm
          h (fiber_contact hx).2 (hCross v hv x hx).symm (hCross w hw x hx).symm
      rcases hPair v hv w hw hvw hNo with hPure | hPure
      · exact hPure.2 ⟨x,(hCross v hv x hx).symm,(fiber_contact hx).2⟩
      · exact hPure.2 ⟨x,(hCross w hw x hx).symm,(fiber_contact hx).2⟩
    omega
  change F.card ≤ 3 at hF3
  have hP0 : P.card = 0 := by omega
  rw [hP0,zero_add]
  split <;> omega

#print axioms six_isolated_holder_slot_bound


open Classical in
theorem eight_spoke_holder_configuration_of_good_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (good : Fin 67 → Fin 67 → Prop)
    (hGood : ∀ a x, good a x → G.Adj x a → Bare G x a)
    (hGeometry :
      let C := (lows H).filter (Bare G u)
      (¬ AtMostFiveHigh.enlargesIn G C (lows H)) ∧
      (∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
        7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v) ∧
      (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) ∧
      (∀ a ∈ C, ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
        v ≠ w → ¬ G.Adj v w → good a v ∨ good a w)) :
    let C := (lows H).filter (Bare G u)
    let F := fiber G C H
    (C.filter (fun a => (F a).card = 3)).card = 4 ∧
    (∀ x ∈ H.erase u, ordinaryContacts G C x = 1) ∧
    (∀ a ∈ C, (F a).card = 0 ∨ (F a).card = 3) ∧
    (∀ a ∈ C, (F a).card = 3 →
      ∃ p ∈ F a, good a p ∧ G.IsClique ((F a).erase p : Set (Fin 67))) := by
  intro C F
  let W := lows H \ C
  let P := fiber G C W
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  obtain ⟨hNoLow,hMeet,hNoTriple,hPair⟩ := hGeometry
  obtain ⟨hDomLow,hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hShape (a : Fin 67) (ha : a ∈ C) := holder_fibre_of_good_anchor_contact hG (good a)
    (fun x hx h => hGood a x h (fiber_contact hx).2) (hNoTriple a ha) (hPair a ha)
  have hSlots (a : Fin 67) (ha : a ∈ C) :
      (F a).card ≤ 3 ∧ (P a).card + (F a).card ≤ 2 + (if (F a).card = 3 then 1 else 0) := by
    have hh := hShape a ha
    refine ⟨hh.1,six_isolated_holder_slot_bound hG (hClique a ha) ?_ ?_ hh.1⟩
    · intro x hx y hy
      exact low_holder_seen hC hCL hC8 ha hx hy (hMeet x (mem_filter.mp hx).1)
    · intro x hx y hy hne hn
      exact (hPair a ha x hx y hy hne hn).elim
        (fun h => Or.inl (hGood a x h (fiber_contact hx).2))
        (fun h => Or.inr (hGood a y h (fiber_contact hy).2))
  have hCenter : ∀ x ∈ C, G.Adj u x := fun x hx => (mem_filter.mp hx).2.1
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hDom (x : Fin 67) (hx : x ∉ C) : ∃ a ∈ C, G.Adj x a := by
    have hp : 0 < ordinaryContacts G C x := by
      by_cases hxH : x ∈ H
      · exact hMeet x hxH C hCL hC hC8 (by change 7 ≤ (C ∩ C).card; rw [inter_self,hC8]; decide)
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
  have hRoot : ordinaryContacts G C u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr hCenter,hC8]
  have hSub : oneContact G C H ⊆ H.erase u := by
    intro x hx
    obtain ⟨hxH,hxOne⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨fun he => ?_,hxH⟩
    subst x
    change ordinaryContacts G C u = 1 at hxOne
    omega
  have hErase : (H.erase u).card = 12 := by rw [card_erase_of_mem hu,hH]
  have hHi := card_le_card hSub
  rw [hErase] at hHi
  rw [← sum_fiber_sizes] at hHi
  rw [← sum_fiber_sizes,← sum_fiber_sizes] at hTotal
  obtain ⟨hFour,hAll,hSizes⟩ := six_isolated_holder_fibres_tight hC8
    (fun a => (P a).card) (fun a => (F a).card) hHi hTotal hSlots
  have hFull : oneContact G C H = H.erase u := by
    apply eq_of_subset_of_card_le hSub
    rw [hErase,← sum_fiber_sizes]
    exact hAll.ge
  refine ⟨hFour,?_,hSizes,fun a ha => (hShape a ha).2⟩
  intro x hx
  have hh : x ∈ oneContact G C H := hFull.symm ▸ hx
  exact (mem_filter.mp hh).2

open Classical in
theorem eight_spoke_holder_configuration
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hGeometry :
      let C := (lows H).filter (Bare G u)
      (¬ AtMostFiveHigh.enlargesIn G C (lows H)) ∧
      (∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
        7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v) ∧
      (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) ∧
      (∀ a ∈ C, ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
        v ≠ w → ¬ G.Adj v w → PureAt G v ∨ PureAt G w)) :
    let C := (lows H).filter (Bare G u)
    let F := fiber G C H
    (C.filter (fun a => (F a).card = 3)).card = 4 ∧
    (∀ x ∈ H.erase u, ordinaryContacts G C x = 1) ∧
    (∀ a ∈ C, (F a).card = 0 ∨ (F a).card = 3) ∧
    (∀ a ∈ C, (F a).card = 3 →
      ∃ p ∈ F a, PureAt G p ∧ G.IsClique ((F a).erase p : Set (Fin 67))) :=
  eight_spoke_holder_configuration_of_good_contact hG hNo14 hH hu hu8
    (fun _ x => PureAt G x) (fun a _ h ha => h a ha) hGeometry

#print axioms eight_spoke_holder_configuration_of_good_contact
#print axioms eight_spoke_holder_configuration

open Classical in
theorem noP_six_isolated_holder_configuration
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
    let F := fiber G C H
    (C.filter (fun a => (F a).card = 3)).card = 4 ∧
    (∀ x ∈ H.erase u, ordinaryContacts G C x = 1) ∧
    (∀ a ∈ C, (F a).card = 0 ∨ (F a).card = 3) ∧
    (∀ a ∈ C, (F a).card = 3 →
      ∃ p ∈ F a, PureAt G p ∧ G.IsClique ((F a).erase p : Set (Fin 67))) :=
  eight_spoke_holder_configuration hG hNo14 hH hu hu8
    (noP_six_isolated_holder_geometry hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hGrade hu hu8)

#print axioms noP_six_isolated_holder_configuration
end Erdos151.Order67.ThirteenHighThirteen
