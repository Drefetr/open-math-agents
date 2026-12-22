import Order67ThirteenHighElevenZeroSixSpokeMixedPair
import Order67ThirteenHighElevenZeroSixSpokeEightSixMates
import Order67ThirteenHighElevenZeroSixSpokeMixedLocalNine
import Order67ThirteenHighElevenZeroSixSpokeMixedTenProfile

/-! A mixed pair gives a local nine with three grade-nine highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_mixed_local_high_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hu : u ∈ H) (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6) :
    ∃ T : Finset (Fin 67), T ⊆ H ∧ G.IsIndepSet T ∧ T.card = 3 ∧ bareRow G u ∩ H ⊆ T ∧
      (∀ x ∈ T, bareDegree G x = 9) ∧ (∀ w ∈ H, bareContacts G T w ≤ 2) := by
  let A := bareRow G u
  let S := A ∩ H
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hS2 : S.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hL6 : (A \ H).card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change _ + S.card = A.card at h
    omega
  obtain ⟨a,ha,x,hxH,y,hyH,hx,hy,hxy⟩ :=
    rank_eleven_six_spoke_no_nine_six_eight_six_mixed_pair c hH hAlpha hSp hGrade hNo hu hu8 hu6
  let Q : Finset (Fin 67) := {x,y}
  let I := A.erase a ∪ Q
  have hRet {C I : Finset (Fin 67)} (hCA : C ⊆ A) (hCI : C ⊆ I) :
      C.card ≤ bareContacts G I u :=
    card_le_card (fun x hx => mem_filter.mpr ⟨hCI hx,(mem_filter.mp (hCA hx)).2⟩)
  have hRetL {C I : Finset (Fin 67)} (hCA : C ⊆ A \ H) (hCI : C ⊆ I) :
      C.card ≤ bareContacts G (I \ H) u := card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCI hx,(mem_sdiff.mp (hCA hx)).2⟩,
      (mem_filter.mp (mem_sdiff.mp (hCA hx)).1).2⟩)
  have hSwap (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67))
      (hT : ∀ x ∈ T, OrdinaryPrivateAt G A a x) (hTI : G.IsIndepSet T) :
      let I := A.erase a ∪ T
      G.IsIndepSet I ∧ I.card = 7 + T.card ∧ (I ∩ H).card ≤ 2 + (T ∩ H).card ∧
        7 ≤ bareContacts G I u ∧ 5 ≤ bareContacts G (I \ H) u := by
    intro I
    have hDis : Disjoint (A.erase a) T := disjoint_left.mpr fun x hx hy =>
      (hT x hy).1 (mem_of_mem_erase hx)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => (hT y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) h.symm
      · exact (hT x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
      · exact hTI hx hy hne
    have hIC : I.card = 7 + T.card := by
      change (A.erase a ∪ T).card = _
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hA8]
    have hSub : I ∩ H ⊆ (A ∩ H) ∪ (T ∩ H) := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxI).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase h,hxH⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hxH⟩))
    have hW := (card_le_card hSub).trans (card_union_le _ _)
    change (I ∩ H).card ≤ S.card + (T ∩ H).card at hW
    have hr := hRet (I := I) (erase_subset a A) subset_union_left
    rw [card_erase_of_mem ha,hA8] at hr
    let L := (A \ H).erase a
    have hLL : L ⊆ A \ H := erase_subset _ _
    have hLI : L ⊆ I := fun x hx =>
      mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_erase hx,(mem_sdiff.mp (mem_of_mem_erase hx)).1⟩)
    have hL : 5 ≤ L.card := by
      by_cases haL : a ∈ A \ H
      · change 5 ≤ ((A \ H).erase a).card
        rw [card_erase_of_mem haL,hL6]
      · change 5 ≤ ((A \ H).erase a).card
        rw [erase_eq_of_notMem haL,hL6]
        decide
    exact ⟨hI,hIC,by omega,by omega,hL.trans (hRetL hLL hLI)⟩
  have hne : x ≠ y := fun h => hyH (h ▸ hxH)
  have hQPriv (z : Fin 67) (hz : z ∈ Q) : OrdinaryPrivateAt G A a z := by
    simp only [Q,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hQI : G.IsIndepSet Q :=
    indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hxy)
  obtain ⟨hI,hIC,hW,hR,hL⟩ := hSwap a ha Q hQPriv hQI
  change G.IsIndepSet I at hI
  change I.card = 7 + Q.card at hIC
  rw [card_pair hne] at hIC
  have hI9 : I.card = 9 := hIC
  change (I ∩ H).card ≤ 2 + (Q ∩ H).card at hW
  change 7 ≤ bareContacts G I u at hR
  change 5 ≤ bareContacts G (I \ H) u at hL
  have hIHi : I ∩ H = insert x (A.erase a ∩ H) := by
    ext z
    simp only [I,Q,mem_inter,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h | rfl | rfl,hz⟩
      · exact Or.inr ⟨h,hz⟩
      · exact Or.inl rfl
      · exact (hyH hz).elim
    · rintro (rfl | ⟨hz,hzH⟩)
      · exact ⟨Or.inr (Or.inl rfl),hxH⟩
      · exact ⟨Or.inl hz,hzH⟩
  have hWidth : (I ∩ H).card ≤ 3 := by
    rw [hIHi]
    have hSub : A.erase a ∩ H ⊆ S := fun z hz => mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
    have hUpper := (card_insert_le x (A.erase a ∩ H)).trans (Nat.add_le_add_right (card_le_card hSub) 1)
    omega
  have hKeepI (hThree : (I ∩ H).card = 3) : S ⊆ I ∩ H := by
    have hSub : A.erase a ∩ H ⊆ S := fun z hz => mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
    have hSize := card_insert_le x (A.erase a ∩ H)
    rw [←hIHi,hThree] at hSize
    have h := eq_of_subset_of_card_le hSub (show S.card ≤ (A.erase a ∩ H).card by omega)
    rw [hIHi,←h]
    exact subset_insert _ _
  have hNotStep (J : Finset (Fin 67)) (hJ : G.IsIndepSet J)
      (hj : OrdinaryEnlargementStep G I J) : False := by
    have hJ10 : J.card = 10 := by rw [hj.size,hI9]
    have hChain : EnlargementChain I J 1 := .step hj.size hj.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    have hLowJ := rank_eleven_six_spoke_retained_low_contacts (G := G) (H := H) (u := u) 1 hj.lost
    let R := I.filter (Bare G u)
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J (filter_subset (Bare G u) I))).trans hj.lost
    have hPart := card_inter_add_card_sdiff R J
    change (R ∩ J).card + (R \ J).card = bareContacts G I u at hPart
    change (R \ J).card ≤ 1 at hLoss
    have hSub : R ∩ J ⊆ J.filter (Bare G u) := fun z hz =>
      mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
    have hCJ := card_le_card hSub
    change (R ∩ J).card ≤ bareContacts G J u at hCJ
    have hKeepJ (hFive : (J ∩ H).card = 5) : S ⊆ J ∩ H := by
      have hThree : (I ∩ H).card = 3 := by omega
      intro z hz
      have hZI := hKeepI hThree hz
      have hzH := (mem_inter.mp hZI).2
      refine mem_inter.mpr ⟨?_,hzH⟩
      by_contra hn
      have hS : (J ∩ H) ∩ I ⊆ (I ∩ H).erase z := by
        intro t ht
        obtain ⟨htJ,htH⟩ := mem_inter.mp (mem_inter.mp ht).1
        exact mem_erase.mpr ⟨fun h => hn (h ▸ htJ),mem_inter.mpr ⟨(mem_inter.mp ht).2,htH⟩⟩
      have hOld := card_le_card hS
      rw [card_erase_of_mem hZI,hThree] at hOld
      have hNew := (card_le_card (sdiff_subset_sdiff_left I (inter_subset_left : J ∩ H ⊆ J))).trans
        (enlargement_chain_bounds hChain).2.2
      have h := card_sdiff_add_card_inter (J ∩ H) I
      omega
    have hAtU (hFive : (J ∩ H).card = 5) : 2 ≤ bareContacts G (J ∩ H) u := hS2 ▸
      card_le_card (fun z hz => mem_filter.mpr ⟨hKeepJ hFive hz,(mem_filter.mp (mem_inter.mp hz).1).2⟩)
    obtain ⟨hFive,_,hTypes⟩ := rank_eleven_six_spoke_no_nine_six_mixed_ten_profile
      c hH hAlpha hSp hGrade hNo hu hJ hJ10 (by omega) (by omega) (by omega) hAtU
    obtain ⟨z,hz,hn⟩ := rank_eleven_six_spoke_no_nine_six_eight_six_has_other_mate
      c hH hAlpha hSp hGrade hNo hu hu8 hu6
    exact hn (hTypes z (hKeepJ hFive hz))
  have hLoc : OrdinaryLocal G I := by
    by_contra hn
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hn
    exact hNotStep J hJ hStep
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  obtain ⟨hThree,hNine,_,_,hOut⟩ := rank_eleven_grade_nine_near_seven_local_nine_profile
    c hGrade hI hLoc hI9 huI hWidth hR
  refine ⟨I ∩ H,inter_subset_right,hI.mono (coe_subset.mpr inter_subset_left),hThree,
    hKeepI hThree,hNine,?_⟩
  intro w hw
  have hMon (J : Finset (Fin 67)) (hSub : I ∩ H ⊆ J) :
      bareContacts G (I ∩ H) w ≤ bareContacts G J w :=
    card_le_card (filter_subset_filter _ hSub)
  by_cases hwu : w = u
  · subst w
    have hCut := (bare_row_cut (G := G) (H := H) u).2
    change S.card = bareContacts G H u at hCut
    exact (hMon H inter_subset_right).trans (by omega)
  by_cases hwI : w ∈ I
  · have hZero : bareContacts G (I ∩ H) w = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro z hz hAdj
      exact hI hwI (mem_inter.mp hz).1 hAdj.1.ne hAdj.1
    omega
  · exact (hMon I inter_subset_left).trans
      (hOut w (mem_erase.mpr ⟨hwu,mem_sdiff.mpr ⟨mem_univ _,hwI⟩⟩))

#print axioms rank_eleven_six_spoke_mixed_local_high_support
end Erdos151.Order67
