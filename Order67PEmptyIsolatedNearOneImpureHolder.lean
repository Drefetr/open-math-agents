import Order67PEmptySixIsolatedHolderSlots

/-! The private-holder contradiction when each near set has at most one impure high. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn ordinaryContacts fiber fiber_private fiber_contact fiber_card_le_two
  low_holder_seen induced_local_of_no_enlargement oneContact sum_fiber_sizes four_clique_absurd)
open ElevenHighThirteen (lows spokes)

open Classical in
theorem noP_near_one_impure_holder_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hNoLocalNine : ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → I.card = 9 →
      (I ∩ H).card = 2 → 7 ≤ bareContacts G (I \ H) u → ¬ OrdinaryLocal G I)
    (hH : H.card = 13)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hNear : ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → 9 ≤ I.card →
      (I ∩ H).card + 16 ≤ 2 * I.card → 16 ≤ I.card + bareContacts G (I \ H) u →
      (I ∩ H).card + 16 = 2 * I.card ∧ ∀ x ∈ I ∩ H, ∀ y ∈ I ∩ H, x ≠ y →
        (∀ z ∉ H, G.Adj x z → Bare G x z) ∨ (∀ z ∉ H, G.Adj y z → Bare G y z)) :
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
      T.card = 2 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (∀ z ∉ H, G.Adj x z → Bare G x z) ∨ (∀ z ∉ H, G.Adj y z → Bare G y z) := by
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
  have hSlots (a : Fin 67) (ha : a ∈ C) : (P a).card + (F a).card ≤ 2 ∨
      ((P a).card = 0 ∧ (F a).card = 3 ∧
        ∃ w ∈ F a, Bare G w a ∧
          (∀ x ∈ F a, x ≠ w → ¬ G.Adj w x ∧ ¬ Bare G x a) ∧
          G.IsClique ((F a).erase w : Set (Fin 67))) := by
    have hP2 : (P a).card ≤ 2 := fiber_card_le_two hG (hLowClique a ha)
    by_cases hHighClique : G.IsClique (F a : Set (Fin 67))
    swap
    · unfold SimpleGraph.IsClique Set.Pairwise at hHighClique
      push Not at hHighClique
      obtain ⟨x,hx,y,hy,hxy,hMiss⟩ := hHighClique
      let T : Finset (Fin 67) := {x,y}
      have ht : T.card = 2 := card_pair hxy
      have hTF : T ⊆ F a := insert_subset hx (singleton_subset_iff.mpr hy)
      have hTI : G.IsIndepSet T := indep_insert_of_misses
        (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
        (fun z hz => by rw [mem_singleton.mp hz]; exact hMiss)
      obtain ⟨_,hPure⟩ := hLift a ha T hTF hTI ht.ge
      have haN := (mem_sdiff.mp (hCL ha)).2
      obtain ⟨w,hw,hwBare⟩ : ∃ w ∈ F a, Bare G w a := by
        rcases hPure x (by simp [T]) y (by simp [T]) hxy with h | h
        · exact ⟨x,hx,h a haN (fiber_contact hx).2⟩
        · exact ⟨y,hy,h a haN (fiber_contact hy).2⟩
      have hAway (z : Fin 67) (hz : z ∈ F a) : ¬ G.Adj w z :=
        fun h => hwBare.2 ⟨z,h.symm,(fiber_contact hz).2⟩
      let Q := (F a).erase w
      have hQ : G.IsClique Q := by
        intro z hz t ht hzt
        by_contra hnt
        have hzF := mem_of_mem_erase hz
        have htF := mem_of_mem_erase ht
        let R : Finset (Fin 67) := {z,t}
        have hR : G.IsIndepSet R := indep_insert_of_misses
          (by simp : G.IsIndepSet ({t} : Finset (Fin 67)))
          (fun v hv => by rw [mem_singleton.mp hv]; exact hnt)
        have hI := indep_insert_of_misses (x := w) hR (by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · exact hAway _ hzF
          · rw [mem_singleton.mp hv]
            exact hAway t htF)
        have hSub : insert w R ⊆ F a := insert_subset hw (insert_subset hzF (singleton_subset_iff.mpr htF))
        have hCard : (insert w R).card = 3 := by
          rw [card_insert_of_notMem (by simp [R,(ne_of_mem_erase hz).symm,(ne_of_mem_erase ht).symm]),
            show R.card = 2 from card_pair hzt]
        have hh := (hLift a ha (insert w R) hSub hI (by omega)).1
        omega
      have hQ2 : Q.card ≤ 2 := by
        by_contra! h
        obtain ⟨R,hR,hR3⟩ := exists_subset_card_eq (show 3 ≤ Q.card by omega)
        have hTri : G.IsNClique 3 R := ⟨hQ.subset (coe_subset.mpr hR),hR3⟩
        exact hG _ (hTri.insert (a := a) fun z hz => (fiber_contact (mem_of_mem_erase (hR hz))).2.symm)
      have hP0 : (P a).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hwBare.2 ⟨z,(hCross a ha w hw z hz).symm,(fiber_contact hz).2⟩
      have hCard : Q.card + 1 = (F a).card := by
        have hf := card_erase_of_mem hw
        have hPos := card_pos.mpr ⟨w,hw⟩
        change Q.card = (F a).card - 1 at hf
        omega
      by_cases hF3 : (F a).card = 3
      · refine Or.inr ⟨hP0,hF3,w,hw,hwBare,?_,hQ⟩
        intro x hx hxw
        refine ⟨hAway x hx,?_⟩
        intro hBareX
        have hxQ : x ∈ Q := mem_erase.mpr ⟨hxw,hx⟩
        have hPos : 0 < (Q.erase x).card := by
          rw [card_erase_of_mem hxQ]
          omega
        obtain ⟨z,hz⟩ := card_pos.mp hPos
        obtain ⟨hzx,hzQ⟩ := mem_erase.mp hz
        exact hBareX.2 ⟨z,(hQ hxQ hzQ hzx.symm).symm,(fiber_contact (mem_of_mem_erase hzQ)).2⟩
      · exact Or.inl (by omega)
    apply Or.inl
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
  change 20 ≤ (∑ a ∈ C, (P a).card) + ∑ a ∈ C, (F a).card at hTotal
  let E := C.filter (fun a => (F a).card = 3)
  have hBound (a : Fin 67) (ha : a ∈ C) :
      (P a).card + (F a).card ≤ 2 + if a ∈ E then 1 else 0 := by
    rcases hSlots a ha with h | ⟨hp0,hf3,_⟩
    · omega
    · have he : a ∈ E := mem_filter.mpr ⟨ha,hf3⟩
      simp [he,hp0,hf3]
  have hCap := sum_le_sum hBound
  have hEF : C.filter (fun a => a ∈ E) = E := by ext a; simp [E]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,hEF,sum_const,smul_eq_mul,mul_one,hC8] at hCap
  have hE4 : 4 ≤ E.card := by omega
  have hEFsum : (∑ a ∈ E, (F a).card) = 3 * E.card := by
    rw [sum_congr (s₂ := E) rfl (fun a ha => (mem_filter.mp ha).2),sum_const,smul_eq_mul,mul_comm]
  have hHCsub : oneContact G C H ⊆ H.erase u := by
    intro z hz
    obtain ⟨hzH,hz1⟩ := mem_filter.mp hz
    refine mem_erase.mpr ⟨?_,hzH⟩
    intro hzU
    subst z
    have he : C.filter (G.Adj u) = C := filter_eq_self.mpr hCenter
    change (C.filter (G.Adj u)).card = 1 at hz1
    rw [he,hC8] at hz1
    omega
  have hHolderSum : (∑ a ∈ C, (F a).card) = (oneContact G C H).card :=
    sum_fiber_sizes G C H
  have hH12 : (H.erase u).card = 12 := by rw [card_erase_of_mem huH,hH]
  have hSum12 : (∑ a ∈ C, (F a).card) ≤ 12 := by
    rw [hHolderSum,← hH12]
    exact card_le_card hHCsub
  have hPart := sum_sdiff (f := fun a => (F a).card) (show E ⊆ C from filter_subset _ _)
  have hAll : oneContact G C H = H.erase u := by
    apply eq_of_subset_of_card_le hHCsub
    omega
  have hOutside : (∑ a ∈ C \ E, (F a).card) = 0 := by omega
  have hEvery (z : Fin 67) (hzH : z ∈ H) (hzu : z ≠ u) : ∃ a ∈ E, z ∈ F a := by
    have hz : z ∈ oneContact G C H := hAll.symm ▸ mem_erase.mpr ⟨hzu,hzH⟩
    obtain ⟨_,hc⟩ := mem_filter.mp hz
    obtain ⟨a,he⟩ := card_eq_one.mp hc
    have hzF : z ∈ F a := mem_filter.mpr ⟨hzH,he⟩
    have haC := (fiber_contact hzF).1
    have haE : a ∈ E := by
      by_contra hn
      have hh := single_le_sum (s := C \ E) (f := fun a => (F a).card)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨haC,hn⟩)
      have hp := card_pos.mpr ⟨z,hzF⟩
      omega
    exact ⟨a,haE,hzF⟩
  have hTriple (a : Fin 67) (ha : a ∈ E) :
      ∃ w ∈ F a, Bare G w a ∧
        (∀ x ∈ F a, x ≠ w → ¬ G.Adj w x ∧ ¬ Bare G x a) ∧
        G.IsClique ((F a).erase w : Set (Fin 67)) := by
    obtain ⟨haC,ha3⟩ := mem_filter.mp ha
    rcases hSlots a haC with h | ⟨_,_,h⟩
    · change (F a).card = 3 at ha3
      omega
    · exact h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨haC,ha3⟩ := mem_filter.mp ha
  obtain ⟨w,hw,hwB,hRest,hClique⟩ := hTriple a ha
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((F a).erase w).card by
    rw [card_erase_of_mem hw,ha3]; decide)
  obtain ⟨hyw,hyF⟩ := mem_erase.mp hy
  have hwH := (mem_filter.mp hw).1
  have hyH := (mem_filter.mp hyF).1
  have hNon := (hRest y hyF hyw).2
  let T : Finset (Fin 67) := {w,y}
  let I := C.erase a ∪ T
  have hTF : T ⊆ F a := insert_subset hw (singleton_subset_iff.mpr hyF)
  have hT : T.card = 2 := card_pair hyw.symm
  have hTI : G.IsIndepSet T := indep_insert_of_misses
    (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
    (fun z hz => by rw [mem_singleton.mp hz]; exact (hRest y hyF hyw).1)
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
    rw [card_union_of_disjoint hDis,card_erase_of_mem haC,hC8]
  have hEq : I ∩ H = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hx | hx
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
      · exact hx
    · exact fun x hx => mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
  have hI9 : I.card = 9 := by omega
  have hI2 : (I ∩ H).card = 2 := hEq ▸ hT
  have hKeepI : 7 ≤ bareContacts G (I \ H) u := by
    have hh := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
    rw [card_erase_of_mem haC,hC8] at hh
    exact hh.trans (hRetention I)
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI (hNoLocalNine hI hI9 hI2 hKeepI)
  have hJ10 : J.card = 10 := by rw [hStep.size,hI9]
  have hLost := hStep.lost
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hR6 : 6 ≤ bareContacts G (J \ H) u := by
    have hSub : C.erase a ⊆ I := subset_union_left
    have hh := (card_le_card (sdiff_subset_sdiff_left J hSub)).trans hLost
    have hPart := card_sdiff_add_card_inter (C.erase a) J
    rw [card_erase_of_mem haC,hC8] at hPart
    have hIn : (C.erase a) ∩ J ⊆ C ∩ J :=
      inter_subset_inter (erase_subset _ _) Subset.rfl
    have hBound := (card_le_card hIn).trans (hRetention J)
    omega
  obtain ⟨hSat,hPure⟩ := hNear hJ (by omega) (by omega) (by omega)
  have hStay : I ∩ H ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hyJ : y ∈ J := hStay (mem_inter.mpr ⟨mem_union_right _ (by simp [T]),hyH⟩)
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let R := (J ∩ H) \ I
  have hR2 : R.card = 2 := by
    have hh := card_sdiff_add_card_inter (J ∩ H) I
    have he : (J ∩ H) ∩ I = I ∩ H := by
      ext z
      simp only [mem_inter]
      exact ⟨fun ⟨⟨_,hzH⟩,hzI⟩ => ⟨hzI,hzH⟩,
        fun ⟨hzI,hzH⟩ => ⟨⟨hStay (mem_inter.mpr ⟨hzI,hzH⟩),hzH⟩,hzI⟩⟩
    rw [he,hI2] at hh
    change R.card + 2 = (J ∩ H).card at hh
    omega
  have hNew (z : Fin 67) (hz : z ∈ R) : ∃ b ∈ E, b ∈ I \ J ∧ z ∈ F b := by
    obtain ⟨⟨hzJ,hzH⟩,hzI⟩ := (mem_sdiff.mp hz).imp_left mem_inter.mp
    obtain ⟨b,hb,hzF⟩ := hEvery z hzH (fun h => huJ (h ▸ hzJ))
    have hba : b ≠ a := by
      intro he
      subst b
      have hzw : z ≠ w := fun h => hzI (mem_union_right _ (h ▸ (by simp [T] : w ∈ T)))
      have hzy : z ≠ y := fun h => hzI (mem_union_right _ (h ▸ (by simp [T] : y ∈ T)))
      exact hJ hzJ hyJ hzy (hClique (mem_erase.mpr ⟨hzw,hzF⟩) hy hzy)
    have hbI : b ∈ I := mem_union_left _ (mem_erase.mpr ⟨hba,(mem_filter.mp hb).1⟩)
    have hbJ : b ∉ J := fun h => hJ hzJ h ((fiber_contact hzF).2.ne) (fiber_contact hzF).2
    exact ⟨b,hb,mem_sdiff.mpr ⟨hbI,hbJ⟩,hzF⟩
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨b,hb,hbLost,hxF⟩ := hNew x hx
  obtain ⟨c,_,hcLost,hzF⟩ := hNew z hz
  have he : c = b := card_le_one.mp hLost c hcLost b hbLost
  have hzF' : z ∈ F b := he ▸ hzF
  obtain ⟨v,hv,hvB,hvRest,_⟩ := hTriple b hb
  obtain ⟨t,htR,htF,htB⟩ : ∃ t ∈ R, t ∈ F b ∧ ¬ Bare G t b := by
    by_cases hxv : x = v
    · exact ⟨z,hz,hzF',(hvRest z hzF' (fun h => hxz (hxv.trans h.symm))).2⟩
    · exact ⟨x,hx,hxF,(hvRest x hxF hxv).2⟩
  have htJH := (mem_sdiff.mp htR).1
  have hty : t ≠ y := fun h => (mem_sdiff.mp htR).2 (h ▸ mem_union_right _ (by simp [T] : y ∈ T))
  have haN := (mem_sdiff.mp (hCL haC)).2
  have hbN := (mem_sdiff.mp (hCL (mem_filter.mp hb).1)).2
  rcases hPure t htJH y (mem_inter.mpr ⟨hyJ,hyH⟩) hty with h | h
  · exact htB (h b hbN (fiber_contact htF).2)
  · exact hNon (h a haN (fiber_contact hyF).2)

#print axioms noP_near_one_impure_holder_impossible
end Erdos151.Order67.ThirteenHighThirteen
