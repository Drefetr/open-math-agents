import Order67ThirteenHighElevenZeroSixSpokeMixedPhysicalHelpers

/-! Seven omitted highs and the selected Y give the width-six cover certificate. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_mixed_width_six_impossible
    (cert : ∀ (i : Fin 107) (M : Finset (Fin 7)), checkMixedCoverSix i M)
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (h6 : (I ∩ H).card = 6) : False := by
  let S := I ∩ H
  let W := H \ I
  let P := S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
  let Y := S.filter (fun x => bareDegree G x = 9)
  change S.card = 6 at h6
  have hCases := (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI hI11).2
  obtain ⟨_,hY1,hP5⟩ := hCases.resolve_right (fun h => by have := h.1; change S.card = 7 at this; omega)
  change Y.card = 1 at hY1
  change P.card = 5 at hP5
  obtain ⟨p,hpY⟩ := card_eq_one.mp hY1
  have hp : p ∈ Y := hpY.symm ▸ mem_singleton_self p
  obtain ⟨hpS,hp9⟩ := mem_filter.mp hp
  have hpH := (mem_inter.mp hpS).2
  have hpI := (mem_inter.mp hpS).1
  have hpNotP : p ∉ P := fun h => by have := (mem_filter.mp h).2.1; omega
  have hSP : insert p P = S := by
    have hPsub : P ⊆ S := filter_subset _ _
    apply eq_of_subset_of_card_le (insert_subset hpS hPsub)
    rw [card_insert_of_notMem hpNotP,hP5,h6]
  have hYrow : spokes G H p = 5 := by
    have hs := hNo p hpH hp9
    have h := (rank_eleven_six_spoke_local_eleven_budget (u := p) c hH hAlpha hSp hI hI11).1
    change S.card + (∑ x ∈ S, (6 - spokes G H x)) ≤ 7 at h
    have hh := single_le_sum (s := S) (f := fun x => 6 - spokes G H x) (fun _ _ => Nat.zero_le _) hpS
    omega
  have hBounds := (rank_eleven_six_spoke_mixed_maximum_crossing_bounds c hH hAlpha hSp hGrade hNo hI hI11).2
  have hCross := (hBounds.resolve_right
    (fun h => by have := h.1; change S.card = 7 at this; omega)).2.2
  have hW7 : W.card = 7 := by
    have hp := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hp
    change W.card + S.card = H.card at hp
    omega
  obtain ⟨i,e,he,hAdj⟩ := mixed_bare_label (G := G) hW7 atlasLevel7Rows (m := 107) (fun B hB => by
    obtain ⟨Q,hQ,hIso⟩ := atlasEightCover7 B hB
    exact ⟨Q,by simpa [atlasEightReps7] using hQ,hIso⟩)
  let B := atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])
  let M : Finset (Fin 7) := univ.filter (fun a => Bare G p (e a))
  have heW (a : Fin 7) : e a ∈ W := he ▸ mem_map.mpr ⟨a,mem_univ _,rfl⟩
  have hM4 : M.card = 4 := by
    have hPre := mixed_bare_cut_preimage he (filter_subset (Bare G p) W)
    have hEq : univ.filter (fun a => e a ∈ W.filter (Bare G p)) = M := by
      ext a
      simp [M,heW a]
    rw [hEq] at hPre
    have ht := mixed_bare_cut_total_degree (G := G) (H := H) (I := I) p
    have hZero : bareContacts G S p = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro x hx hxB
      exact hI hpI (mem_inter.mp hx).1 hxB.1.ne hxB.1
    change bareContacts G S p + bareContacts G W p + spokes G H p = bareDegree G p at ht
    have hFour : bareContacts G W p = 4 := by omega
    change (W.filter (Bare G p)).card = 4 at hFour
    rw [←card_map e,hPre,hFour]
  have hIndependent (a : Fin 7) (ha : a ∈ M) (b : Fin 7) (hb : b ∈ M) : ¬ B.Adj a b := by
    intro h
    exact (mem_filter.mp ha).2.2 ⟨e b,(mem_filter.mp hb).2.1.symm,((hAdj a b).mp h).1.symm⟩
  have hPC (a : Fin 7) : bareContacts G P (e a) = if a ∈ M then 1 else 2 := by
    have hCrossA := hCross (e a) (heW a)
    change (S.filter (Bare G (e a))).card = 2 at hCrossA
    rw [←hSP,filter_insert] at hCrossA
    have hNot : p ∉ P.filter (Bare G (e a)) := fun h => hpNotP (mem_filter.mp h).1
    have hiff : Bare G (e a) p ↔ a ∈ M := by
      simp only [M,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.1.symm,fun ⟨z,hz1,hz2⟩ => h.2 ⟨z,hz2,hz1⟩⟩,
        fun h => ⟨h.1.symm,fun ⟨z,hz1,hz2⟩ => h.2 ⟨z,hz2,hz1⟩⟩⟩
    change (P.filter (Bare G (e a))).card = _
    by_cases h : a ∈ M
    · rw [if_pos h]
      rw [if_pos (hiff.mpr h),card_insert_of_notMem hNot] at hCrossA
      omega
    · rw [if_neg h]
      rw [if_neg (fun hb => h (hiff.mp hb))] at hCrossA
      omega
  have hDegree (a : Fin 7) :
      2 + B.degree a + spokes G H (e a) = bareDegree G (e a) := by
    have h := mixed_bare_cut_total_degree (G := G) (H := H) (I := I) (e a)
    change bareContacts G S (e a) + bareContacts G W (e a) + _ = _ at h
    rw [hCross (e a) (heW a)] at h
    rw [mixed_bare_cut_degree he hAdj]
    exact h
  have hNine (a : Fin 7) : bareDegree G (e a) = 9 := by
    have hc : 0 < bareContacts G P (e a) := by rw [hPC]; split <;> decide
    obtain ⟨v,hv⟩ := card_pos.mp hc
    obtain ⟨hvP,hBare⟩ := mem_filter.mp hv
    obtain ⟨hvS,hv8,hv6⟩ := mem_filter.mp hvP
    obtain ⟨T,_,_,_,hSub,hGradeT,_⟩ := rank_eleven_six_spoke_mixed_local_high_support
      c hH hAlpha hSp hGrade hNo (mem_inter.mp hvS).2 hv8 hv6
    have hRev : Bare G v (e a) := ⟨hBare.1.symm,fun ⟨z,hz1,hz2⟩ => hBare.2 ⟨z,hz2,hz1⟩⟩
    exact hGradeT _ (hSub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hRev⟩,(mem_sdiff.mp (heW a)).1⟩))
  have hDeg (a : Fin 7) : 2 ≤ B.degree a := by
    have hSp5 := hNo (e a) (mem_sdiff.mp (heW a)).1 (hNine a)
    have h := hDegree a
    rw [hNine] at h
    omega
  have hCert := cert i M
  change M.card = 4 → (∀ x ∈ M, ∀ y ∈ M, ¬ B.Adj x y) → (∀ x, 2 ≤ B.degree x) →
    mixedSmallCover (mixedSupportPairSix B M) (fun x => if x ∈ M then 1 else 2) 5 at hCert
  obtain ⟨C,hCost,hCover⟩ := hCert hM4 hIndependent hDeg
  have hHit (v : Fin 67) (hv : v ∈ P) : ∃ a ∈ C, Bare G v (e a) := by
    obtain ⟨hvS,hv8,hv6⟩ := mem_filter.mp hv
    obtain ⟨a,ha,b,hb,T,hab,hva,hvb,hDef,haT,hbT,hTH,hTI,hT3,hT9,hCap⟩ :=
      mixed_physical_pair c hH hAlpha hSp hGrade hNo hI (mem_inter.mp hvS).1
        (mem_inter.mp hvS).2 hv8 hv6
    change a ∈ W at ha
    have haMap : a ∈ univ.map e := he.symm ▸ ha
    obtain ⟨a',_,rfl⟩ := mem_map.mp haMap
    change b ∈ W at hb
    have hbMap : b ∈ univ.map e := he.symm ▸ hb
    obtain ⟨b',_,rfl⟩ := mem_map.mp hbMap
    have hDef' : 3 ≤ B.degree a' ∨ 3 ≤ B.degree b' := by
      have h1 := hDegree a'
      have h2 := hDegree b'
      rw [hNine] at h1 h2
      rcases hDef with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hab' : a' ≠ b' := fun h => hab (congrArg e h)
    have habAdj : ¬ B.Adj a' b' := fun h => hTI haT hbT hab ((hAdj a' b').mp h).1
    have hRel : mixedSupportPairSix B M a' b' := by
      refine ⟨hab',habAdj,hDef',?_⟩
      by_cases hpT : p ∈ T
      · left
        have hMiss (a : Fin 7) (haT : e a ∈ T) : a ∉ M := by
          intro haM
          have h := (mem_filter.mp haM).2.1
          exact hTI hpT haT h.ne h
        refine ⟨hMiss a' haT,hMiss b' hbT,?_⟩
        intro z hz hBoth
        have hpza := (mem_filter.mp hz).2
        have hRev : Bare G (e z) p := ⟨hpza.1.symm,fun ⟨w,hw1,hw2⟩ => hpza.2 ⟨w,hw2,hw1⟩⟩
        let F : Finset (Fin 67) := {p,e a',e b'}
        have hpa : p ≠ e a' := fun h => (mem_sdiff.mp (heW a')).2 (h ▸ hpI)
        have hpb : p ≠ e b' := fun h => (mem_sdiff.mp (heW b')).2 (h ▸ hpI)
        have hF3 : F.card = 3 := by
          change (insert p ({e a',e b'} : Finset (Fin 67))).card = 3
          rw [card_insert_of_notMem (by simp [hpa,hpb]),card_pair hab]
        have hSub : F ⊆ T.filter (Bare G (e z)) := by
          intro w hw
          simp only [F,mem_insert,mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hpT,hRev⟩
          · exact mem_filter.mpr ⟨haT,(hAdj z a').mp hBoth.1.symm⟩
          · exact mem_filter.mpr ⟨hbT,(hAdj z b').mp hBoth.2.symm⟩
        have hl := card_le_card hSub
        change F.card ≤ bareContacts G T (e z) at hl
        have hu := hCap _ (mem_sdiff.mp (heW z)).1
        omega
      · right
        have hTW : T ⊆ W := by
          intro x hx
          refine mem_sdiff.mpr ⟨hTH hx,?_⟩
          intro hxI
          have hxY : x ∈ Y := mem_filter.mpr ⟨mem_inter.mpr ⟨hxI,hTH hx⟩,hT9 x hx⟩
          rw [hpY,mem_singleton] at hxY
          exact hpT (hxY ▸ hx)
        let R : Finset (Fin 7) := univ.filter (fun x => e x ∈ T)
        have hR : R.map e = T := mixed_bare_cut_preimage he hTW
        have hR3 : R.card = 3 := by rw [←card_map e,hR,hT3]
        exact ⟨R,mem_powersetCard.mpr ⟨subset_univ _,hR3⟩,
          mem_filter.mpr ⟨mem_univ _,haT⟩, mem_filter.mpr ⟨mem_univ _,hbT⟩,
          mixed_bare_cut_compatible hAdj (fun z => (mem_sdiff.mp (heW z)).1) hR hR3 hTI hCap⟩
    exact (hCover a' b' hRel).elim (fun h => ⟨a',h,hva⟩) (fun h => ⟨b',h,hvb⟩)
  have hK := mixed_bare_cover_capacity C (Subset.rfl : P ⊆ P) hHit
  simp only [hPC] at hK
  change (∑ a ∈ C, if a ∈ M then 1 else 2) < 5 at hCost
  omega

#print axioms rank_eleven_mixed_width_six_impossible
end Erdos151.Order67
