import Order67PEmptySixIsolatedHolderSlots

/-! The first saturated swap contradicts purity in the isolated grade-nine branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact fiber_private ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_grade_nine_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (H.filter (fun y => spokes G H y = 8)).card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  let F := fiber G C H
  let bad (x : Fin 67) := ∃ y, G.Adj x y ∧ ¬ Bare G x y
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  obtain ⟨hFour,hAll,hSizes,hShape⟩ :=
    noP_six_isolated_holder_configuration hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hIso hGrade huH hu8
  change (C.filter (fun a => (F a).card = 3)).card = 4 at hFour
  have hBad (a : Fin 67) {x y : Fin 67} (hx : x ∈ F a) (hy : y ∈ F a)
      (hxy : G.Adj x y) : bad x := by
    refine ⟨a,(fiber_contact hx).2,fun he => ?_⟩
    exact he.2 ⟨y,hxy.symm,(fiber_contact hy).2⟩
  have hBadOfRest (a : Fin 67) (ha : (F a).card = 3) {p x : Fin 67} (hp : p ∈ F a)
      (hClique : G.IsClique ((F a).erase p : Set (Fin 67))) (hx : x ∈ (F a).erase p) : bad x := by
    have hRest : ((F a).erase p).card = 2 := by rw [card_erase_of_mem hp,ha]
    have hOther : 0 < (((F a).erase p).erase x).card := by rw [card_erase_of_mem hx,hRest]; decide
    obtain ⟨y,hy⟩ := card_pos.mp hOther
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    exact hBad a (mem_of_mem_erase hx) (mem_of_mem_erase hy) (hClique hx hy hyx.symm)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C.filter (fun a => (F a).card = 3)).card by omega)
  obtain ⟨haC,ha3⟩ := mem_filter.mp ha
  obtain ⟨p,hp,hPure,hClique⟩ := hShape a haC ha3
  have hRest : ((F a).erase p).card = 2 := by rw [card_erase_of_mem hp,ha3]
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((F a).erase p).card by omega)
  obtain ⟨hqp,hqF⟩ := mem_erase.mp hq
  have hqBad := hBadOfRest a ha3 hp hClique hq
  have hpq : ¬ G.Adj p q := fun h =>
    (hPure a (fiber_contact hp).2).2 ⟨q,h.symm,(fiber_contact hqF).2⟩
  let T : Finset (Fin 67) := {p,q}
  let I := C.erase a ∪ T
  have hT : T ⊆ F a := insert_subset hp (singleton_subset_iff.mpr hqF)
  have hTH : T ⊆ H := hT.trans (filter_subset _ _)
  have hTI : G.IsIndepSet T := indep_insert_of_misses
    (by simp : G.IsIndepSet ({q} : Finset (Fin 67))) (fun x hx => by rw [mem_singleton.mp hx]; exact hpq)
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
  have hT2 : T.card = 2 := card_pair hqp.symm
  have hI9 : I.card = 9 := by
    change (C.erase a ∪ T).card = 9
    rw [card_union_of_disjoint hDis,card_erase_of_mem haC,hC8,hT2]
  have hIH : I ∩ H = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hx | hx
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
      · exact hx
    · exact fun x hx => mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
  have ht : (I ∩ H).card = 2 := by rw [hIH,hT2]
  have hKeep : C.erase a ⊆ (I \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hx,
      (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2⟩,(mem_filter.mp (mem_of_mem_erase hx)).2⟩
  have hRet := card_le_card hKeep
  rw [card_erase_of_mem haC,hC8] at hRet
  change 8 - 1 ≤ bareContacts G (I \ H) u at hRet
  obtain ⟨J,_,_,huJ,h12,h8,h5,_,_,hDef,hRaw,hOrd⟩ :=
    noP_six_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hGrade huH hu8 hI (by omega) (by omega) (by omega)
  rw [hI9] at hOrd
  have hAtMost := noP_six_isolated_near_terminal_at_most_one_impure hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso hGrade h12 h8 h5 hDef hRaw
  have hGain : (J ∩ H).card = (I ∩ H).card + 2 * (12 - 9) := by omega
  have hRetain := (enlargement_chain_of_full_high_gain hOrd.toEnlargementChain hGain).1
  have hHighCount := enlargement_chain_high_count (H := H) hOrd.toEnlargementChain
  have hSat : (J ∩ H).card + ((I ∩ H) \ J).card = (I ∩ H).card + 2 * (12 - 9) := by omega
  cases hOrd with
  | @step _ K _ m hStep hTail =>
    obtain ⟨hLost,hNew2,hNew,hRemoved,_⟩ := enlargement_step_of_saturated_high_gain
      hStep.size hStep.lost hTail.toEnlargementChain hSat
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (I \ K).card by omega)
    have hbC : b ∈ C.erase a := by
      obtain ⟨hbI,hbJ⟩ := mem_sdiff.mp (hRemoved hb)
      rcases mem_union.mp hbI with hbC | hbT
      · exact hbC
      · exact False.elim (hbJ (hRetain (hIH.symm ▸ hbT)))
    have hNewF : K \ I ⊆ F b := by
      intro x hx
      obtain ⟨hxJI,hxH⟩ := mem_inter.mp (hNew hx)
      have hxJ := (mem_sdiff.mp hxJI).1
      have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
      have hOne := hAll x (mem_erase.mpr ⟨hxu,hxH⟩)
      have hxb := hStep.replacement_adj b hb x hx
      have hRow : C.filter (G.Adj x) = {b} := by
        refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨mem_of_mem_erase hbC,hxb⟩)) ?_).symm
        rw [card_singleton]
        exact hOne.le
      exact mem_filter.mpr ⟨hxH,hRow⟩
    have hb2 : 2 ≤ (F b).card := hNew2 ▸ card_le_card hNewF
    have hb3 : (F b).card = 3 := (hSizes b (mem_of_mem_erase hbC)).resolve_left (show (F b).card ≠ 0 by omega)
    obtain ⟨p',hp',_,hClique'⟩ := hShape b (mem_of_mem_erase hbC) hb3
    have hOther : 0 < ((K \ I).erase p').card := by
      by_cases hp'K : p' ∈ K \ I
      · rw [card_erase_of_mem hp'K,hNew2]; decide
      · rw [erase_eq_of_notMem hp'K,hNew2]; decide
    obtain ⟨x,hx⟩ := card_pos.mp hOther
    obtain ⟨hxp',hxNew⟩ := mem_erase.mp hx
    have hxBad := hBadOfRest b hb3 hp' hClique' (mem_erase.mpr ⟨hxp',hNewF hxNew⟩)
    have hxJH : x ∈ J ∩ H := by
      obtain ⟨hJI,hH⟩ := mem_inter.mp (hNew hxNew)
      exact mem_inter.mpr ⟨(mem_sdiff.mp hJI).1,hH⟩
    have hqIH : q ∈ I ∩ H := hIH.symm ▸ (by simp [T] : q ∈ T)
    have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hRetain hqIH,(mem_inter.mp hqIH).2⟩
    have hxq : x ≠ q := fun he => (mem_sdiff.mp hxNew).2 (he.symm ▸ (mem_inter.mp hqIH).1)
    have hPair : ({x,q} : Finset (Fin 67)) ⊆ (J ∩ H).filter bad :=
      insert_subset (mem_filter.mpr ⟨hxJH,hxBad⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hqJH,hqBad⟩))
    have hh := card_le_card hPair
    rw [card_pair hxq] at hh
    change ((J ∩ H).filter bad).card ≤ 1 at hAtMost
    omega

#print axioms noP_six_isolated_grade_nine_impossible
end Erdos151.Order67.ThirteenHighThirteen
